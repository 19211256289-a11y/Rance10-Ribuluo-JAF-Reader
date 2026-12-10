(* Copyright (C) 2021 Nunuhara Cabbage <nunuhara@haniwa.technology>
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, see <http://gnu.org/licenses/>.
 *)

(* Expect the following menhir warnings when compiling this grammar:
 *
 *  Warning: one state has shift/reduce conflicts.
 *  Warning: one state has reduce/reduce conflicts.
 *  Warning: one shift/reduce conflict was arbitrarily resolved.
 *  Warning: 7 reduce/reduce conflicts were arbitrarily resolved.
 *)
%{

open Jaf

let implicit_void pos = { ty = Void; location = (pos, pos) }

let stmt loc ast =
  { node=ast; delete_vars=[]; loc }

type varinit = {
  name: string;
  loc: location;
  dims: expression list;
  initval: expression option;
}

let vardecl kind is_const type_spec vi =
  {
    name = vi.name;
    location = vi.loc;
    array_dim = List.rev vi.dims;
    is_const;
    is_private = false;
    kind;
    type_spec;
    initval = vi.initval;
    index = None;
  }

let vardecls kind is_const type_spec var_list =
  let vars = List.map (vardecl kind is_const type_spec) var_list in
  match is_const, type_spec.ty with
  | true, Int ->
    (* If initval is omitted, set it to 0 (for the first constant) or the
       previous value + 1 (for subsequent constants). *)
    Base.List.folding_map vars ~init:(make_expr (ConstInt 0), 0) ~f:(fun (base, delta) v ->
        match v.initval with
        | Some e -> ((e, 1), v)
        | None ->
            let value = make_expr (Binary (Plus, base, make_expr (ConstInt delta))) in
            ((base, delta + 1), { v with initval = Some value }))
  | _ -> vars

let func ?(is_lambda = false) loc typespec name params body =
  (* XXX: hack for `functype name(void)` *)
  let plist =
    match params with
    | [{ type_spec = { ty = Void; _ }; _ }] -> []
    | _ -> params
  in
  {
    name;
    loc;
    return = typespec;
    params = plist;
    body;
    is_label = false;
    is_lambda;
    is_private = false;
    index = None;
    class_name = None;
    class_index = None;
    overload_no = 0;
  }

let spec_type (ts : type_specifier) = ts.ty

let rec multidim_array dims t =
  if dims <= 0 then t else multidim_array (dims - 1) (Array t)

%}

%token <int> I_CONSTANT
%token <float> F_CONSTANT
%token <string> C_CONSTANT
%token <string> S_CONSTANT
%token <string> IDENTIFIER
%token <string> THIS_NUMBERED
/* arithmetic */
%token PLUS MINUS TIMES DIV MOD
/* bitwise */
%token LSHIFT RSHIFT BITAND BITOR BITXOR
/* logic/comparison */
%token AND OR LT GT LTE GTE EQUAL NEQUAL REF_EQUAL REF_NEQUAL
/* unary */
%token INC DEC BITNOT LOGNOT
/* assignment */
%token ASSIGN PLUSASSIGN MINUSASSIGN TIMESASSIGN DIVIDEASSIGN MODULOASSIGN
%token ORASSIGN XORASSIGN ANDASSIGN LSHIFTASSIGN RSHIFTASSIGN REFASSIGN
%token SWAP
/* delimiters */
%token LPAREN RPAREN RBRACKET LBRACKET LBRACE RBRACE
%token QUESTION COLON COCO SEMICOLON AT COMMA DOT HASH FATARROW QQ QDOT
/* types */
%token VOID INT LINT FLOAT BOOL STRING HLL_PARAM HLL_FUNC HLL_DELEGATE
/* keywords */
%token IF ELSE WHILE DO FOR SWITCH CASE DEFAULT NULL THIS NEW
%token GOTO CONTINUE BREAK RETURN JUMP JUMPS ASSERT
%token CONST REF ARRAY WRAP FUNCTYPE DELEGATE STRUCT CLASS PRIVATE PUBLIC ENUM
%token INTERFACE IMPLEMENTS FOREACH FOREACH_R OPTION HLL_FUNC2
%token FILE_MACRO LINE_MACRO DATE_MACRO TIME_MACRO GLOBALGROUP UNKNOWN_FUNCTYPE
%token UNKNOWN_DELEGATE

%token EOF

%nonassoc IFX
%nonassoc ELSE

%start jaf
%type <declaration list> jaf

%start hll
%type <declaration list> hll

%start expression_eof
%type <expression> expression_eof

%%

jaf
  : external_declaration* EOF { $1 }
  ;

hll
  : hll_declaration* EOF { $1 }
  ;

expression_eof
  : expression EOF { $1 }
  ;

qualified_name
  : IDENTIFIER { $1 }
  | IDENTIFIER COCO qualified_name { $1 ^ "::" ^ $3 }
  ;

qualified_funcname
  : IDENTIFIER { $1 }
  | BITNOT IDENTIFIER { "~" ^ $2 }
  | IDENTIFIER COCO qualified_funcname { $1 ^ "::" ^ $3 }
  ;

primary_expression
  : qualified_name { make_expr ~loc:$sloc (Ident ($1, UnresolvedIdent)) }
  (* A function called by its AIN name, e.g. `EKeyType@String(x)`. *)
  | qualified_name AT IDENTIFIER { make_expr ~loc:$sloc (Ident ($1 ^ "@" ^ $3, UnresolvedIdent)) }
  | THIS_NUMBERED
    { make_expr ~loc:$sloc (Member (make_expr ~loc:$sloc This, $1, UnresolvedMember)) }
  | BITAND qualified_name { make_expr ~loc:$sloc (FuncAddr ($2, None)) }
  | THIS { make_expr ~loc:$sloc This }
  | NULL { make_expr ~loc:$sloc Null }
  | constant { make_expr ~loc:$sloc $1 }
  | string { make_expr ~loc:$sloc $1 }
  | LPAREN expression RPAREN { {$2 with loc=$sloc} }
  | LBRACKET separated_list(COMMA, assign_expression) RBRACKET
    { make_expr ~loc:$sloc (ArrayLiteral $2) }
  | parameter_list(init_declarator(IDENTIFIER)) FATARROW declaration_specifiers block
    { make_expr ~loc:$sloc (Lambda (func ~is_lambda:true $sloc $3 "<lambda>" $1 (Some $4))) }
  ;

(* Due to the way menhir handles reduce/reduce conflicts, the generation rule
 * for message_statement needs to be placed before the constant rule so that
 * C_CONSTANT at the statement level is treated as a message rather than a
 * character constant. *)
message_statement
  : C_CONSTANT { Message $1 }
  ;

constant
  : I_CONSTANT { ConstInt ($1) }
  | C_CONSTANT { ConstChar ($1) }
  | F_CONSTANT { ConstFloat ($1) }
  (* E_CONSTANT *)
  ;

string
  : S_CONSTANT { ConstString ($1) }
  | FILE_MACRO { ConstString $startpos.Lexing.pos_fname }
  | LINE_MACRO { ConstString (Int.to_string $startpos.Lexing.pos_lnum) }
  (* FUNC_MACRO *)
  | DATE_MACRO {
      let tm = Unix.localtime (Unix.time ()) in
      ConstString (Printf.sprintf "%04d/%02d/%02d" (tm.tm_year + 1900) (tm.tm_mon + 1) tm.tm_mday)
    }
  | TIME_MACRO {
      let tm = Unix.localtime (Unix.time ()) in
      ConstString (Printf.sprintf "%02d:%02d:%02d" tm.tm_hour tm.tm_min tm.tm_sec)
    }
  ;

postfix_expression
  : primary_expression { $1 }
  | postfix_expression LBRACKET expression RBRACKET { make_expr ~loc:$sloc (Subscript ($1, $3)) }
  | primitive_type_specifier LPAREN expression RPAREN { make_expr ~loc:$sloc (Cast ($1, $3)) }
  | postfix_expression arglist { make_expr ~loc:$sloc (Call ($1, $2, UnresolvedCall)) }
  | NEW qualified_name { make_expr ~loc:$sloc (New { ty = Unresolved $2; location = $loc($2) }) }
  | postfix_expression DOT IDENTIFIER { make_expr ~loc:$sloc (Member ($1, $3, UnresolvedMember)) }
  (* A property accessor called by name: `obj.Prop::set(x)`, `obj.Event::add(f)`. *)
  | postfix_expression DOT IDENTIFIER COCO IDENTIFIER
    { make_expr ~loc:$sloc (Member ($1, $3 ^ "::" ^ $5, UnresolvedMember)) }
  | postfix_expression QDOT IDENTIFIER COCO IDENTIFIER
    { let opt = make_expr ~loc:$loc($1) (Unary (NullCond, $1)) in
      make_expr ~loc:$sloc (Member (opt, $3 ^ "::" ^ $5, UnresolvedMember)) }
  | postfix_expression QDOT IDENTIFIER
    { let opt = make_expr ~loc:$loc($1) (Unary (NullCond, $1)) in
      make_expr ~loc:$sloc (Member (opt, $3, UnresolvedMember)) }
  | postfix_expression INC { make_expr ~loc:$sloc (Unary (PostInc, $1)) }
  | postfix_expression DEC { make_expr ~loc:$sloc (Unary (PostDec, $1)) }
  ;

arglist
  : LPAREN separated_nonempty_list(COMMA, option(assign_expression)) RPAREN
    { match $2 with [None] -> [] | _ -> $2 }

unary_expression
  : postfix_expression { $1 }
  | INC unary_expression { make_expr ~loc:$sloc (Unary (PreInc, $2)) }
  | DEC unary_expression { make_expr ~loc:$sloc (Unary (PreDec, $2)) }
  | unary_operator unary_expression { make_expr ~loc:$sloc (Unary ($1, $2)) }
  ;

unary_operator
  : PLUS { UPlus }
  | MINUS { UMinus }
  | BITNOT { BitNot }
  | LOGNOT { LogNot }
  ;

mul_expression
  : unary_expression { $1 }
  | mul_expression TIMES unary_expression { make_expr ~loc:$sloc (Binary (Times, $1, $3)) }
  | mul_expression DIV unary_expression { make_expr ~loc:$sloc (Binary (Divide, $1, $3)) }
  | mul_expression MOD unary_expression { make_expr ~loc:$sloc (Binary (Modulo, $1, $3)) }
  ;

add_expression
  : mul_expression { $1 }
  | add_expression PLUS mul_expression { make_expr ~loc:$sloc (Binary (Plus, $1, $3)) }
  | add_expression MINUS mul_expression { make_expr ~loc:$sloc (Binary (Minus, $1, $3)) }
  ;

shift_expression
  : add_expression { $1 }
  | shift_expression LSHIFT add_expression { make_expr ~loc:$sloc (Binary (LShift, $1, $3)) }
  | shift_expression RSHIFT add_expression { make_expr ~loc:$sloc (Binary (RShift, $1, $3)) }
  ;

rel_expression
  : shift_expression { $1 }
  | rel_expression LT shift_expression { make_expr ~loc:$sloc (Binary (LT, $1, $3)) }
  | rel_expression GT shift_expression { make_expr ~loc:$sloc (Binary (GT, $1, $3)) }
  | rel_expression LTE shift_expression { make_expr ~loc:$sloc (Binary (LTE, $1, $3)) }
  | rel_expression GTE shift_expression { make_expr ~loc:$sloc (Binary (GTE, $1, $3)) }
  ;

eql_expression
  : rel_expression { $1 }
  | eql_expression EQUAL rel_expression { make_expr ~loc:$sloc (Binary (Equal, $1, $3)) }
  | eql_expression NEQUAL rel_expression { make_expr ~loc:$sloc (Binary (NEqual, $1, $3)) }
  | eql_expression REF_EQUAL rel_expression { make_expr ~loc:$sloc (Binary (RefEqual, $1, $3)) }
  | eql_expression REF_NEQUAL rel_expression { make_expr ~loc:$sloc (Binary (RefNEqual, $1, $3)) }
  ;

and_expression
  : eql_expression { $1 }
  | and_expression BITAND eql_expression { make_expr ~loc:$sloc (Binary (BitAnd, $1, $3)) }
  ;

xor_expression
  : and_expression { $1 }
  | xor_expression BITXOR and_expression { make_expr ~loc:$sloc (Binary (BitXor, $1, $3)) }
  ;

ior_expression
  : xor_expression { $1 }
  | ior_expression BITOR xor_expression { make_expr ~loc:$sloc (Binary (BitOr, $1, $3)) }
  ;

logand_expression
  : ior_expression { $1 }
  | logand_expression AND ior_expression { make_expr ~loc:$sloc (Binary (LogAnd, $1, $3)) }
  ;

logor_expression
  : logand_expression { $1 }
  | logor_expression OR logand_expression { make_expr ~loc:$sloc (Binary (LogOr, $1, $3)) }
  ;

coalesce_expression
  : logor_expression { $1 }
  | logor_expression QQ coalesce_expression { make_expr ~loc:$sloc (Binary (NullCoalesce, $1, $3)) }
  ;

cond_expression
  : coalesce_expression { $1 }
  | coalesce_expression QUESTION expression COLON cond_expression { make_expr ~loc:$sloc (Ternary ($1, $3, $5)) }
  ;

assign_expression
  : cond_expression { $1 }
  | unary_expression assign_operator assign_expression { make_expr ~loc:$sloc (Assign ($2, $1, $3)) }
  | unary_expression REFASSIGN assign_expression { make_expr ~loc:$sloc (RefAssignExpr ($1, $3)) }
  ;

assign_operator
  : ASSIGN       { EqAssign }
  | PLUSASSIGN   { PlusAssign }
  | MINUSASSIGN  { MinusAssign }
  | TIMESASSIGN  { TimesAssign }
  | DIVIDEASSIGN { DivideAssign }
  | MODULOASSIGN { ModuloAssign }
  | ORASSIGN     { OrAssign }
  | XORASSIGN    { XorAssign }
  | ANDASSIGN    { AndAssign }
  | LSHIFTASSIGN { LShiftAssign }
  | RSHIFTASSIGN { RShiftAssign }
  ;

expression
  : assign_expression { $1 }
  | expression COMMA assign_expression { make_expr ~loc:$sloc (Seq ($1, $3)) }
  ;

constant_expression
  : cond_expression { $1 }
  ;

primitive_type_specifier
  : VOID         { Void }
  | INT          { Int }
  | LINT         { LongInt }
  | FLOAT        { Float }
  | BOOL         { Bool }
  | STRING       { String }
  | STRUCT       { Struct("struct", -1) }
  | HLL_PARAM    { HLLParam }
  | HLL_FUNC     { HLLFunc }
  | HLL_FUNC2    { HLLFunc2 }
  | HLL_DELEGATE { Delegate (Some ("hll_delegate", -1)) }
  | UNKNOWN_FUNCTYPE { FuncType None }
  | UNKNOWN_DELEGATE { Delegate None }
  ;

atomic_type_specifier
  : primitive_type_specifier { $1 }
  | qualified_name { Unresolved $1 }

type_specifier
  : atomic_type_specifier { $1 }
  (* FIXME: this disallows arrays/wraps of ref-qualified types *)
  | ARRAY AT atomic_type_specifier AT I_CONSTANT { multidim_array $5 $3 }
  | ARRAY AT atomic_type_specifier { Array $3 }
  | ARRAY AT REF atomic_type_specifier AT I_CONSTANT { multidim_array $6 (Ref $4) }
  | ARRAY AT REF atomic_type_specifier { Array (Ref $4) }
  | ARRAY AT OPTION LT declaration_specifiers GT { Array (Option (spec_type $5)) }
  (* An array of any element type; used in the HLL declarations of AIN v11+. *)
  | ARRAY { Array HLLParam }
  | WRAP AT type_specifier { Wrap $3 }
  | OPTION LT declaration_specifiers GT { Option (spec_type $3) }

statement
  : declaration_statement { stmt $sloc $1 }
  | label_statement { stmt $sloc $1 }
  | switch_statement { stmt $sloc $1 }
  | compound_statement { stmt $sloc $1 }
  | expression_statement { stmt $sloc $1 }
  | selection_statement { stmt $sloc $1 }
  | iteration_statement { stmt $sloc $1 }
  | jump_statement { stmt $sloc $1 }
  | message_statement { stmt $sloc $1 }
  | objswap_statement { stmt $sloc $1 }
  | assert_statement { stmt $sloc $1 }
  ;

switch_statement
  : CASE constant_expression COLON { Case $2 }
  | DEFAULT COLON { Default }
  ;

declaration_statement
  : declaration(IDENTIFIER) { Declarations $1 }

label_statement
  : IDENTIFIER COLON { Label $1 }
  ;

compound_statement
  : block { match $1 with [] -> EmptyStatement | _ -> Compound $1 }
  ;

block
  : LBRACE nonempty_list(statement) RBRACE { $2 }
  | LBRACE RBRACE { [] }
  ;

expression_statement
  : SEMICOLON { EmptyStatement }
  | expression SEMICOLON
    { match ($1 : expression).node with
      | RefAssignExpr (lhs, rhs) -> RefAssign (lhs, rhs)
      | _ -> Expression ($1) }
  ;

selection_statement
  : IF LPAREN expression RPAREN statement %prec IFX
    { If ($3, $5, stmt ($endpos, $endpos) EmptyStatement) }
  | IF LPAREN expression RPAREN statement ELSE statement
    { If ($3, $5, $7) }
  | SWITCH LPAREN expression RPAREN LBRACE statement+ RBRACE
    { Switch ($3, $6) }
  ;

iteration_statement
  : WHILE LPAREN expression RPAREN statement { While ($3, $5) }
  | DO statement WHILE LPAREN expression RPAREN { DoWhile ($5, $2) }
  | FOR LPAREN expression_statement expression? SEMICOLON expression? RPAREN statement
    { For (stmt $loc($3) $3,
           $4,
           $6,
           $8)
    }
  | FOR LPAREN declaration(IDENTIFIER) expression? SEMICOLON expression? RPAREN statement
    { For (stmt $loc($3) (Declarations $3),
           $4,
           $6,
           $8)
    }
  | foreach_keyword LPAREN IDENTIFIER preceded(COMMA, IDENTIFIER)? COLON expression RPAREN statement
    { ForEach { fe_var = $3; fe_var_type = None; fe_index = $4; fe_reverse = $1;
                fe_array = $6; fe_body = $8; fe_var_decl = None;
                fe_index_decl = None; fe_container = None } }
  (* `foreach (T var : array)`: the element type of an array whose element
     type is unknown (the `array` of an HLL function) *)
  | foreach_keyword LPAREN type_specifier IDENTIFIER preceded(COMMA, IDENTIFIER)? COLON expression RPAREN statement
    { ForEach { fe_var = $4;
                fe_var_type = Some { ty = $3; location = $loc($3) };
                fe_index = $5; fe_reverse = $1; fe_array = $7; fe_body = $9;
                fe_var_decl = None; fe_index_decl = None; fe_container = None } }
  ;

%inline foreach_keyword
  : FOREACH { false }
  | FOREACH_R { true }
  ; 

jump_statement
  : GOTO IDENTIFIER SEMICOLON { Goto ($2) }
  | CONTINUE SEMICOLON { Continue }
  | BREAK SEMICOLON { Break }
  | RETURN expression? SEMICOLON { Return ($2) }
  | JUMP qualified_name SEMICOLON { Jump $2 }
  | JUMPS expression SEMICOLON { Jumps $2 }
  ;

objswap_statement
  : expression SWAP expression SEMICOLON { ObjSwap ($1, $3) }

assert_statement
  : ASSERT LPAREN expression RPAREN SEMICOLON
    { let args =
        match ($3 : expression).node with
        (* assert(cond, "text", "file", line): the operands of ASSERT given
           explicitly (sys4dc prints the ones of the original code). Any
           four operands, not only literals: the types are checked, and a
           non-literal one is not silently read as a comma expression. *)
        | Seq ({ node = Seq ({ node = Seq (cond, text); _ }, file); _ }, line) ->
            [Some cond; Some text; Some file; Some line]
        | _ ->
            [Some $3;
             Some (make_expr ~loc:$loc($3) (ConstString (expr_to_string $3)));
             Some (make_expr ~loc:$loc($1) (ConstString $startpos.Lexing.pos_fname));
             Some (make_expr ~loc:$loc($1) (ConstInt $startpos.pos_lnum))] in
      Expression (make_expr ~loc:$sloc (Call (make_expr ~loc:$loc($1) (Ident ("assert", UnresolvedIdent)), args, UnresolvedCall))) }

declaration(X)
  : CONST declaration_specifiers separated_nonempty_list(COMMA, init_declarator(X)) SEMICOLON
    { { decl_loc = $sloc; typespec = $2; is_const_decls = true; vars = vardecls LocalVar true $2 $3 } }
  | declaration_specifiers separated_nonempty_list(COMMA, init_declarator(X)) SEMICOLON
    { { decl_loc = $sloc; typespec = $1; is_const_decls = false; vars = vardecls LocalVar false $1 $2 } }
  ;

declaration_specifiers
  : REF type_specifier { { location = $sloc; ty = Ref $2 } }
  | type_specifier { { location = $sloc; ty = $1 } }
  ;

init_declarator(X)
  : declarator(X) ASSIGN assign_expression { { $1 with initval = Some $3; loc = $sloc } }
  | declarator(X) { $1 }
  ;

declarator(X)
  : X { { name=$1; dims=[]; initval=None; loc=$sloc } }
  | array_allocation(X) { $1 }
  ;

array_allocation(X)
  : X LBRACKET expression RBRACKET { { name=$1; loc=$sloc; initval=None; dims=[$3] } }
  | array_allocation(X) LBRACKET expression RBRACKET
    { { $1 with dims = $3 :: $1.dims; loc = $sloc } }
  ;

external_declaration
  : declaration(qualified_name)
    { Global { $1 with vars = (List.map (fun d -> { d with kind = GlobalVar }) $1.vars) } }
  | ioption(declaration_specifiers) qualified_funcname parameter_list(init_declarator(IDENTIFIER)) block
    { Function (func $sloc (Option.value $1 ~default:(implicit_void $symbolstartpos)) $2 $3 (Some $4)) }
  (* A prototype. sys4dc writes one for a function it could not decompile. *)
  | ioption(declaration_specifiers) qualified_funcname parameter_list(init_declarator(IDENTIFIER)) SEMICOLON
    { Function (func $sloc (Option.value $1 ~default:(implicit_void $symbolstartpos)) $2 $3 None) }
  (* The prototype of a function known by its AIN name: `string E@String(E value);`,
     the function that the AIN v11+ compiler generates for an enum E. *)
  | declaration_specifiers qualified_name AT IDENTIFIER parameter_list(init_declarator(IDENTIFIER)) SEMICOLON
    { Function (func $sloc $1 ($2 ^ "@" ^ $4) $5 None) }
  | HASH qualified_name LPAREN VOID? RPAREN block
    { Function { (func $sloc (implicit_void $symbolstartpos) $2 [] (Some $6)) with is_label=true } }
  | FUNCTYPE declaration_specifiers qualified_name functype_parameter_list SEMICOLON
    { FuncTypeDef (func $sloc $2 $3 $4 None) }
  | DELEGATE declaration_specifiers qualified_name functype_parameter_list SEMICOLON
    { DelegateDef (func $sloc $2 $3 $4 None) }
  | struct_or_class qualified_name implements_clause LBRACE struct_declaration* RBRACE SEMICOLON
    { StructDef ({ loc = $sloc; is_class = $1; is_interface = false;
                   implements = $3; name = $2; decls = $5 }) }
  | INTERFACE qualified_name LBRACE struct_declaration* RBRACE SEMICOLON
    { StructDef ({ loc = $sloc; is_class = true; is_interface = true;
                   implements = []; name = $2; decls = $4 }) }
  | ENUM enumerator_list SEMICOLON
    { Enum ({ loc=$sloc; name=None; values=$2 }) }
  | ENUM qualified_name enumerator_list SEMICOLON
    { Enum ({ loc=$sloc; name=Some $2; values=$3 }) }
  | GLOBALGROUP IDENTIFIER SEMICOLON
    { GlobalGroup { name = $2; loc = $loc; vardecls = [] } }
  | GLOBALGROUP IDENTIFIER LBRACE declaration(qualified_name)* RBRACE
    {
      let update_decls ds = { ds with vars = (List.map (fun d -> { d with kind = GlobalVar }) ds.vars) } in
      GlobalGroup { name = $2; loc = $loc; vardecls = List.map update_decls $4 }
    }

hll_declaration
  : declaration_specifiers IDENTIFIER parameter_list(declarator(IDENTIFIER)) SEMICOLON
    { Function (func $sloc $1 $2 $3 None) }

%inline struct_or_class
  : STRUCT { false }
  | CLASS { true }
  ;

implements_clause
  : { [] }
  | IMPLEMENTS separated_nonempty_list(COMMA, qualified_name) { $2 }
  ;

enumerator_list
  : LBRACE enumerators RBRACE { $2 }
  ;

(* A comma-separated list with an optional trailing comma. *)
enumerators
  : enumerator { [$1] }
  | enumerator COMMA { [$1] }
  | enumerator COMMA enumerators { $1 :: $3 }
  ;

enumerator
  : IDENTIFIER ASSIGN constant_expression { ($1, Some $3) }
  | IDENTIFIER { ($1, None) }
  ;

parameter_declaration(X)
  : declaration_specifiers X { vardecl Parameter false $1 { $2 with loc=$sloc } }
  ;

parameter_list(X)
  : LPAREN separated_list(COMMA, parameter_declaration(X)) RPAREN { $2 }
  | LPAREN VOID RPAREN { [] }
  ;

functype_parameter_declaration
  : declaration_specifiers { vardecl Parameter false $1 { name="<anonymous>"; dims=[]; initval=None; loc=$sloc } }
  | parameter_declaration(declarator(IDENTIFIER)) { $1 }
  ;

functype_parameter_list
  : LPAREN separated_list(COMMA, functype_parameter_declaration) RPAREN { $2 }
  ;

struct_declaration
  : access_specifier COLON
    { AccessSpecifier $1 }
  | CONST declaration_specifiers separated_nonempty_list(COMMA, init_declarator(IDENTIFIER)) SEMICOLON
    { let vars = vardecls ClassVar true $2 $3 in
      MemberDecl { decl_loc=$sloc; typespec=$2; is_const_decls = true; vars } }
  | declaration_specifiers separated_nonempty_list(COMMA, init_declarator(IDENTIFIER)) SEMICOLON
    { let vars = vardecls ClassVar false $1 $2 in
      MemberDecl { decl_loc=$sloc; typespec=$1; is_const_decls = false; vars } }
  | declaration_specifiers method_name parameter_list(init_declarator(IDENTIFIER)) opt_body
    { Method (func $sloc $1 $2 $3 $4) }
  | IDENTIFIER parameter_list(init_declarator(IDENTIFIER)) opt_body
    { Constructor (func $sloc (implicit_void $symbolstartpos) $1 $2 $3) }
  | BITNOT IDENTIFIER LPAREN RPAREN opt_body
    { Destructor (func $sloc (implicit_void $symbolstartpos) ("~" ^ $2) [] $5) }
  ;

(* `Prop::get` and `Prop::set` are the accessors of a property (AIN v11+). *)
method_name
  : IDENTIFIER { $1 }
  | IDENTIFIER COCO IDENTIFIER { $1 ^ "::" ^ $3 }
  ;

access_specifier
  : PUBLIC { Public }
  | PRIVATE { Private }
  ;

opt_body
  : SEMICOLON { None }
  | block { Some $1 }
  ;
