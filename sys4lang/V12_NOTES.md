# AIN v12 (Rance 10) support — working notes

Goal: `sys4c patch` (and later `build`) for AIN v12, so that functions decompiled by
`sys4dc` from Rance10.ain can be edited as JAF and compiled back.

Started 2026-11-23 from upstream master e2bb0fc (v0.10.0+).

## Environment

- opam root `<opam-root>`, switch `sys4` (OCaml 5.3.0, mingw). Logs in `<dev-scripts>`.
- opam.exe: `%LOCALAPPDATA%\Microsoft\WinGet\Packages\OCaml.opam_Microsoft.Winget.Source_8wekyb3d8bbwe\opam.exe`
- Build: `$env:OPAMROOT='<opam-root>'; opam exec --switch=sys4 -- dune build` (run from PowerShell, not Git Bash).
- Test corpus: `<workspace>/outputs\decompile-20261123\work\`
  - `norm.sj.ain` — Rance10.ain with GBK strings remapped to valid SJIS (see `tools\ainstr.py`).
  - sys4dc output of it (regenerate into `src_sj`; `src` is the same tree mapped back to Chinese).

## What upstream already has

- `lib/common/ain.ml` reads/writes v11/v12/v14 section layouts (name2, is_lambda, interfaces).
- `sys4dc` decompiles 99% of Rance 10 functions (officially "not yet supported").
- `sys4c` codegen targets <= v8 value semantics (S_REF/SR_REF/S_POP, `CALLMETHOD funcno`).
  `sys4c compile --ain-version 12` writes a v12 container but with v8-style code.
- `sys4c patch` rejects version > 8 (`patch.ml` line ~770).

## v12 surface syntax emitted by sys4dc that the parser rejects

| construct | example | count in Rance 10 |
|---|---|---|
| template-like names | `array@SASPair<string, float> x;`, `DG_Func<int>`, `SetValue<IParts, float>(...)` | thousands |
| interface | `interface IActivity { ... };` | 52 |
| implements | `class X implements IActivity {` | 251 |
| auto-property backing field | `float <Rate> = 1.0;` | many |
| property accessors | `void Rate::set(float value);` / `float Rate::get();` | 13k decls |
| typed enum | `enum EPartsState { Normal = 1, ... };` | 131 |
| lambda | `(int a, int b) => void { ... }` | 3104 |
| foreach | `foreach (x : this.list) {` | 1000 |
| null-coalescing / null-conditional | `a?.b ?? false` | 977 |
| `array@ref T` | `array@ref activity::detail::CActivity` | many |
| member default values | `float <Rate> = 1.0;` in class body | many |
| message with call | `'text' A;` | few |

## v12 bytecode conventions (from lib/decompiler/blockEval.ml and out.jam)

- No S_REF / SR_REF / S_POP / SR_POP. Strings, structs, arrays are pages: load with
  `REF`, copy with `A_REF`, free temporaries with `DELETE`, drop with `POP`.
- Method call: `<obj>; PUSH funcno; <args>; CALLMETHOD argc`. Virtual/interface call
  loads funcno from the vtable (`.PUSHVMETHOD` in alice jam).
- `ref int` etc. are fat references `(page, slot)`; `REFREF` loads one; `R_ASSIGN` stores one.
- Interface values are `(obj, vtable offset)` pairs; `X_ICAST struct` casts.
- Option values push two stack slots.
- Arrays/strings use `CALLHLL Array|String <func> <type>`.
- Lambda body is inlined in the enclosing function, skipped by a `JUMP`; captured
  variables are reached through `PUSHLOCALPAGE; X_GETENV`.
- `<dummy : ...>` locals hold temporaries (`右辺値参照化用` etc.).

## Plan

1. Front end: lexer/parser/AST for the table above; parse the whole Rance 10 project.
2. Declarations + type analysis for v12 types.
3. New v12 code generator; metric = share of functions whose recompiled bytecode is
   identical to the base AIN (jump targets and string numbers normalised).
4. `patch` for v12.

## Dev loop (scripts in <dev-scripts>)

- `build.ps1 -Target build|runtest` (PowerShell) — dune build / tests (13 s).
- `regen.sh` — re-decompile norm.sj.ain into work/src_sj with the local sys4dc.
- `syncheck.sh <tag>` — `sys4c check-syntax` over the project (1870/1870 files parse).
- `verify.sh <tag>` — `SYS4C_VERIFY_REPORT=1 sys4c patch ...`: declarations vs base AIN (8 mismatches left: classes whose constructor failed to decompile).
- `check.sh <tag> [n]` — `SYS4C_CHECK_ONLY=1`: type-check all 37k bodies, error histogram (3 s).
- `test/roundtrip/run.sh` must stay PASS (old AIN versions).
- `ex.py <log> <regex> [k]` — the smallest functions with a given FAIL/DIFF reason, source and
  raw jam side by side; `ex.py -n <name>` by name. `one.sh <tag> <regex>` — full exp/got of a DIFF.
  `mkindex.py` rebuilds work/func_index.tsv after `regen.sh`.

## Status

- [x] M1 parse all v12 syntax.
- [x] M2a declarations bind to base AIN (overloads by signature + ordinal, HLL overloads by position,
      interfaces/wrap two-slot variables, enums, delegates compared by signature).
- [x] M2b type analysis of bodies: 26,542 errors at first run -> 818 (check c6). Done: this in
      accessor definitions, member access on interfaces/wrap/option, properties (getter call node;
      assignment keeps the getter call on the left side for the code generator), foreach variables,
      HLL generic params, overload selection by arity then types, `new S(args)`, `T(e)` casts,
      implicit declaration in `x = T(e)`, lambdas see outer locals, prototypes for functions that
      sys4dc failed on (sys4dc prints `ret name(params);`), enum <-> int, NULL <-> objects.
      Left (long tail): lambdas passed as hll_func/delegate args with ref params (64), lambda ->
      class conversion (25), `<dummy : ...>` printed by sys4dc as an argument (17), Math.Max with 4
      args (HLL overload with different arity), `===` with NULL on interfaces, void functions that
      return a value (141, hand-written assembly in the mod: not fixable).
      NOTE: type analysis in v11 mode is permissive on purpose (TypeRules.v11_rules); it must infer
      types for the code generator, not reject programs.
- [x] M3 v12 code generator: `lib/compiler/codegen12.ml` (new backend), `verify12.ml` (comparator).
      `cmp.sh <tag>` = `SYS4C_COMPARE=1`: every function is compiled alone and compared with the
      base code. Three tiers of success, then DIFF and FAIL:
      - match: the same instructions (strings, messages and switch tables by content);
      - equiv: the same after `Verify12.normalize` (branch forms: `IFNZ a; JUMP b; a:` = `IFZ b`,
        `NOT; IFZ` = `IFNZ`, `cmp; IFNZ` = `negated cmp; IFZ`, a dead JUMP after a JUMP);
      - release: the same without the `.LOCALDELETE` sequences (the original releases temporaries
        again at the end of blocks and before break/continue; those are no-ops at run time).
      2026-11-24 (h18): match=28326 equiv=189 release=238 diff=903 fail=1353 of 31009 bodies.
      2026-11-24 evening (j4): match=29189 equiv=324 release=187 diff=741 fail=568 (95.8%
      equivalent). 324 of the diffs start at a CALLHLL: 285 call the neighbour function
      of the Array library (At 56/57, First 58..61, Last 62/63, ShallowCopy 4/5: two
      declarations with the same name and parameters; the original calls the second one, sys4c
      the first; probably the versions for a const / non-const receiver, like method twins, not
      verified), and 39 have another type argument (hand-written mod assembly, e.g.
      `tt.Numof()` with 13). A function with a type error
      is now a FAIL in the compare mode (as in a real patch), 151 functions.
      The comparison also accepts the other version (const / non-const receiver) of a virtual
      method (`Verify12.twin_alternatives`, counted as equiv).
      The compare mode tries 8 variants (ifnz_jump_style, const_receiver, not_branch_style).
- [x] M4a `sys4c patch` runs end to end on v12; lambdas of a patched function keep their function
      numbers (`base_lambdas` in patch.ml: n-th lambda in the source = n-th lambda in the code).
      `patchtry.sh e2e2 <9 functions>` then `sys4dc --move-to-original-file` on the result gives the
      original sources back (lambdas, foreach, switch, `?.`, `??`, delegates, property setters).
- [x] M4b in-game test of 6 recompiled functions (2026-11-23, see outputs\sys4c-ingame-test-20261123).
- [x] AIN read + write is lossless for Rance 10 (`rewrite_check.sh`: 0 differing bytes).
- [ ] Left in the code generator (see `cmp.sh` FAIL/DIFF lists; all are small groups now):
      - `?.`: `x?.Prop = v`, a chain of class methods on a cast (`T(e)?.M()`), an option passed
        as an argument (the whole call is skipped when it is NULL), `(a?.b = v) ?? v`;
      - sources that sys4dc prints incompletely (`<dummy : ...>` as an argument, `assert`,
        enum `String`), constructors chosen by lambda arguments, `Delegate.Set` on an untyped
        delegate, `x[i]` on a string;
      - releases: the original sometimes releases a variable of a loop body, sometimes not
        (`PUSHLOCALPAGE | JUMP`); lambdas emitted before an enclosing `if`;
      - `(lv ? a.P : b.Q)` with two property getters.
- [x] Array library twins (At, First, Last, ShallowCopy, Min, Max: two declarations with the
      same name and parameters): the base code never calls the first one (none of the 508 call sites; the counts per declaration are in the 2026-11-24 record),
      so sys4c picks the last identical declaration (typeAnalysis.ml). 2026-11-24 night (k1):
      match=29425 equiv=330 release=212 diff=474 fail=568.
- [~] Hand-written assembly of the mod: 399 functions failed in sys4dc on 2026-11-24
      (`regen_1124.log`); 29 are left (see "Hand-written bytecode" below). Of the 399 now:
      49 match, 11 release, 224 diff, 86 do not compile, 29 not decompiled (k18).
- [x] New functions through patch on v12 (2026-11-25 evening): global functions, functions in the
      namespace of a class (`S::f` that S does not declare), and new methods of an existing class
      (a `class S { ... }` in a --source with only method declarations is merged into the project
      class; see "New functions in patches" below). New member variables and new globals: not
      supported on v12 (globals give a clear error).

## Hand-written bytecode (sys4dc, 2026-11-24 night)

The mod edits `out.jam` by hand, so its functions do not have the shapes of the compiler.
What sys4dc does about it now (lib/decompiler):

- controlFlow.ml: a branch that fits no structure becomes `if (c) goto L;` (`goto_if`,
  `branch_to_goto`), also when an enclosing structure swallowed it (`linearize`); an if-else
  whose end is not in the region, a non-for, a backward jump at the end of a then clause all
  fall back to `reduce_if_then`. Labels inside blocks are kept, so gotos into blocks happen.
- codeSection.ml: the instruction after a lambda takes the address of the `JUMP` over the
  lambda; other branches to it follow (`moved`).
- blockEval.ml idioms: `<call>; DUP; <use>; SWAP; DELETE` (a call result released by hand,
  `is_released_copy`; `ctx.kept` refuses a second use of the kept value), a void call over the
  DUP'ed receiver, a bare `<lvalue>; INC/DEC`, a `RETURN` without a value after a return.
  The `<dummy : 右辺値参照化用>` test is by "右辺" only: the translation changed 値 to 值, which
  had hidden ~40 functions of the original compiler (`ref ?? value`).
- basicBlock.ml merge rules: `(c1 && c2 ...) ? a : b` with direct jumps to the second arm,
  `(a || b) ? x : y` at statement start (`reclaim_or_ternary`).
- Spill mode (blockEval.ml header comment; `Need_spill`, `Need_force`; driver in
  decompile.ml `run`): when the normal pass fails, the function is decompiled again; a value
  that stays on the stack over a statement or over the end of a block of a spill range moves
  into a temporary `_stN` (one per stack position and type; objects as `ref T`). A join whose
  paths leave different values at a position forces the temporary of that position
  (`forced_temps`). Unreachable blocks of a spill range are dropped. After 80 ranges the whole
  function is one range. Failures that are not expression shapes (merge_inflows, backward
  inflow, a block reached both by an inflow and by a jump, an expression that never
  completes) raise Need_spill instead of producing something.
- Leaked dummies (decompile.ml `with_named_dummies`): a `<dummy ...>` variable that is still
  read after the transforms (a hand-edited foreach, a reused temporary) is renamed `_tmpN`,
  declared at the top, and decompiled as an ordinary variable; `(tmp <- f()).m()` is split
  into two statements (`hoist_named_dummy_assignments`, also for any `ref` variable).
- transform.ml: `hoist_escaping_decls` (a variable used outside the block of its declaration
  or before it; not for-init, not the release marker of a cast variable),
  `declare_undeclared_locals`.
- Hacks of the mod that have a spelling now: an object stored in an int `n = int(obj)`, a
  string passed for an int `f(int(""))`, an int used as an object `T(n)` (argument or
  comparison), a function declared void that returns a value (sys4dc declares it int;
  `fix_void_functions_returning_values`; sys4c patch accepts base void / project int).
  sys4c: `Cast (Int, object|string)` and `Cast (Struct, int)` compile to the operand.
- A reference variable can be assigned a call result (`x <- f()`, typeRules.check_ref_assign).
- sys4c variableAlloc: the temporary of a library call that returns `ref array` gets the type
  of the receiver; a variable whose type still has a library placeholder takes the type of
  the same variable of the base function, or is an error (it used to be written as type 74,
  which made the patched AIN unreadable; found by fixpoint.py).

Tools (<dev-scripts>, copies in devtools/): `loop.sh <tag>` (regen + compare + status of the
399 + regressions against cmp_k1.log), `dcerr.py` / `dcctx.py <regex>` / `dcshow.py <name>`
(classify, cluster by instruction context, show one error), `jamaddr2.py <name> <addr>`
(norm_raw.jam with real addresses), `fstat.py <log> <regex>`, `locs.py <regex> fresh` (type
errors with their source line; `SYS4C_ERR_LOC=1`), `one_dc.py <name> [addr,...]`
(`SYS4DC_SKIP_INSN` decompiles as if instructions were absent), `fixpoint.py <log>`.

`fixpoint.py`: patches the decompiled source of the formerly failing functions that compile
into a copy of the AIN (real `sys4c patch --source`), decompiles the result and compares the
text per function. k18: 236 patched, 199 same, 37 differ (goto vs if/else structure in the
ones looked at; not all were read), 40 not tested (the name exists twice in the source).
Same text does not prove that the first decompilation read the hand-written code correctly.

Later the same night (k22: match=29526 equiv=379 release=226 diff=761 fail=489, 27 not
decompiled): codegen12 `(opt.P = v) ?? d` (setter on the option value; without a value the
result is d) and `r ?? d` for a reference to a number (the `<dummy : rvalue>` holds d;
variableAlloc); `compile_option_method`. sys4dc: `check_labels` (a goto into an arm of
`c ? a : b` makes the statement a spill range), entry stack seeds (`seed_entries`: a block
reached only from later blocks, e.g. the inc clause of a for loop, is first assumed to
start empty), dead blocks that fail to evaluate are dropped. `remain2.py <log>` groups all
that is left; `misslabel.py <name>`.

Ｔ生成支援状态 (FUNC 35774, 596 KB of hand-written code) and more, same night (k27:
match=29528 equiv=381 release=226 diff=766 fail=484, 23 not decompiled):
- Caller's `this`: PUSHSTRUCTPAGE in a function that is not a method is printed
  `Class(this)` (`Decompile.caller_this_class`: the class of a delegate member that the code
  calls, or the Class:: of the function name; `CodeGen.caller_this`). sys4c: `this` outside a
  class has type int (typeAnalysis), `T(this)` is the handle cast.
- controlFlow.ml `analyze`: the backward scan used `CFG.prev node` after a reduction that
  can remove the node (the do-while marker fallback), which ended the scan and left
  everything before it as gotos. Fixed. `has_outside_entry`: in a spill-mode function a
  forward branch is an `if` only when no jump from outside enters its body (hand-written code
  jumps to the function exit from everywhere).
- blockEval.ml: `hoist_kept` (a call result kept on the stack over a statement and used
  again moves into a temporary assigned before the first use; `resolve_kept_hook` in
  `emit_statement`; the old failure "used by two statements" is gone in spill mode); the code
  after a RETURN in the same block is dropped in spill mode.
- void functions that return a string (`S_PUSH; RETURN`, not methods) are declared string.
- `int(e)` where an enum value is used in int arithmetic or `%d`.
- The function has three stack bugs (out.jam lines 2607389, 2663212, 2694315; see the
  2026-11-24 record, round 5). With them it does not decompile. For diagnosis:
  `SYS4DC_TOLERATE_JUNK=1` (a path that reaches a join with extra values above the ones of
  another path is reported `JUNK:` and decompiled as if it dropped them; `DEAD:` lists the
  dropped blocks), `SYS4DC_DEPTH=addr:n,...` (the depth of a join), `SYS4DC_SKIP_INSN`,
  `SYS4DC_SPILL_ALL`, `SYS4DC_DEBUG_CF`. `imbalance.py <name>` finds them one by one;
  `genstat.py`, `gendiff.py`, `locbugs.py` are for this function.
  With `SYS4DC_SKIP_INSN=d96a7a SYS4DC_DEPTH=ddd082:3,e048c0:3 SYS4DC_TOLERATE_JUNK=1` on the
  corpus it decompiles to 23,433 lines, compiles, and the second decompilation differs in 17
  small places.

Not decompiled (the list below is of the 29 of k18; 23 are left): caller's `this` in a global function (`PUSHSTRUCTPAGE` in
Ｔ生成支援状态, SkillEffectProcessFactory::CreateOnePost, Character::GetMaxStar, Ｐ支援状态追加);
an int variable used as an object without a known class (RSatella*, RKitePunch, RTime*);
stack imbalance (Ｔ生成支援状态: a `POP` after the void `Scenes::RunAdv#1` in the 4568 branch,
out.jam line 2607389; PlayerAttackProcess@Process, SkillApCostCalculator::Calc,
Scenes::RunGetNewCard); a `RETURN` without a value in a non-void function; a few singles.
Do not compile (86): ~40 `ref ?? value` and `x?.P ?? d` shapes of the original compiler that
codegen12 lacks, ~15 type errors (`s.<Event> += this.M` with another delegate type, `return
-1` for a string/array, names), unresolved labels (a label inside an expression), others.

2026-11-25 afternoon (round 6; k35: match=29544 equiv=383 release=228 diff=782 fail=462; of
the 399 formerly undecompilable functions 9 are left in the corpus, 8 in the deployed AIN):
- Int handles: an int local/member/return/argument that holds an object handle gets its class
  from the bytecode (`Decompile.find_handle_classes`, up to 5 rounds: methods called on it,
  delegates called on its members, NEW / call results assigned to it, function return classes,
  call-site parameter classes); `TypeAnalysis.handle_class` then prints `Class(x).member`, and
  `int(obj)` (`as_handle`) where an object is stored in / returned as / passed as an int.
- `wrap<T>` loop variable of a foreach that is no longer a foreach: `ref T n; n <- a[i];`
  (typeAnalysis FatRef/R_ASSIGN case; codeGen `ref_locals`; transform: a `ref T x = e`
  declaration split by the escaping-variable pass becomes `x <- e`). codegen12: RefAssign to a
  ref scalar = compile_slot; compile_fat_ref; R_ASSIGN; POP; POP (as the original foreach).
- Spill mode and array literals in progress (`Array.Free` / `Array.PushBack` chained on a DUP
  of the array, kept over a branch): `BlockEval.array_chain` turns them into statements on the
  array variable (`a = [x, y];`, `a.PushBack(z);`); the DUP copy reuses the first one
  (`spill_stack`); `merge_conditional` does not make a `?:` of two such arms in spill mode.
  A complete literal (also under A_REF) spilled is `a = [...]` and the array stays on the stack.
- Enum helper functions (E::Numof, E::Parse(string), E::Parse(int), E::GetList, E::IsExist)
  are not decompiled; sys4dc now prints their prototypes after the enum declaration in
  classes.jaf (`CodeGen.print_enum_functions`), so calls compile (24 functions failed with
  "Undefined variable: E::Numof"). The base records option<E> of Parse with enum type 91
  (Enum2): `Patch.type_matches` accepts Enum2 n against Enum n.
- Lexer: `option<E>` without a blank lexed `<E>` as one identifier (the rule for `<Prop>`):
  after the keyword `option` a `<` is always LT (`option_lt`).
- `reachable_blocks` stops at the first RETURN/JUMP of a block (hand-written code after a
  RETURN that no jump targets is in the same block, and dead). A block that `t.reachable`
  contains passes its exit stacks on even right after a JUMP (the cases of a switch).
- Spill ranges start where the unfinished expression starts (`expr_start`: after the last
  statement the region completed), not at the first block of the region; a block is in a range
  when the range starts inside it (`block_in_spill_range`). Fixes BattleLog@SkillName::get,
  whose first statement is ordinary `?.`/`??` code.
- First-pass retry in spill mode for any analysis exception (Option.value_exn too).
- Last resort `BasicBlock.tolerate_junk` (stderr warning): a path that leaves a value on the
  stack at a join (a missing POP in hand-written code) is decompiled as if it dropped it; the
  value is kept in a temporary, so its side effects stay (`_st0 = (result.Cost -= 9);`).
  Scenes::RunGetNewCard (`g_clearPointBonus.SumValues(9)` for "<运输队>", result never popped)
  and SkillApCostCalculator::Calc (a property set without POP before a JUMP, 0x4a2752).
- Diagnostics: `SYS4DC_TRACE_BB=lo-hi` (hex; blocks and settle/dead flags; RETRY lines with the
  exception of each retry), `SYS4DC_TRACE_ASSIGN=1` (the typing of every assignment).
Left (8 in the deployed AIN), all hand-written: RSatellaRecord / RSatellaTransfer /
RSatellaClearLoans (a member index computed at run time into rSatella loan0..loan13: needs a
language extension); RETURN without a value in a non-void function (message::detail::全文快进中确认
after the void SnapShotSaveManager::Load(0); フラグ确认 after the void 勋章ＧＥＴ(1); Ｔ通关奖励加成
for "动荡的兰斯城"); Ｔ初始化１ (a second POP after Ｔ友方卡牌生成("ＰＧ-７(鬼)") at 0xd38bcc: stack
underflow); QuestScenes::RunCardDialog (`S_ASSIGN` on `id` without the REF, 0x4500c2: the string
goes to heap slot 0). These are bugs of the bytecode; the fixes would be out.jam edits.

2026-11-25 evening (lint; out.jam fixed, deployed 20:38):
- `SYS4DC_LINT=1` (blockEval `lint_report`, buffered in `lint_buffer` and printed by
  Decompile.decompile_function for the last analysis pass only): `LINT <function> <address>
  return-without-value | underflow | return-with-N-extra-values [values]`; the analysis goes on as
  if a 0 was there, so one run lists all of them. With `SYS4DC_TOLERATE_JUNK=1` the `JUNK:` lines add
  the joins with an extra value. `devtools/lint_run.py` runs it on the editor's normalized base and
  decodes the names; `lint_ctx.py` shows the instructions around each address (norm.ain is
  disassembled with `--no-macros`; for functions with lambdas inside, read the raw dump
  `alice ain dump -C` instead); `linedepth.py` is a straight-line depth check for scenario code.
- What it found in the deployed base, and what was done (out.jam, `devtools/ainfix_1125.py`, 44
  edits; record in outputs/ain-stackfix-20261125): the 8 sites above, 13 more RETURNs without a
  value in フラグ确认, 20 exits of Ｔ生成支援状态 that kept a legacy 0/1 on the stack of a void
  function (a six-relics edit; the decompiled source is unchanged), Assistant@StandFlatName::get
  (`S_PUSH s; IFNZ` without a compare), Scenes::RunCharacterSetting (a bool result not popped), a
  scenario call with one argument too many (■全揺れ中 in t230). After the fix the editor's sys4dc
  decompiles all but RSatella*. Not bugs / not changed: ShoppingCardView@InitParts (a RETURN in a
  hand-written ?: on a path that cannot run), 9 functions declared void that return values (the
  callers use them), switch 406 (an unused switch table with stale entries), dead code after a
  JUMP/RETURN (GetAttackCount, GetActiveSkillIcon).

## New functions in patches (2026-11-25 evening)

- Already in upstream patch.ml: a function body that is not in the base AIN gets a new FUNC entry
  (`Ain.add_function` in `patch_allocator#function_index`); lambdas of a new function are new
  functions. Tried on v12 (tests in outputs/patch-newfunc-20261125/tests): forward references,
  overloads, default arguments, ref / array / ref array parameters, `S::f` in a class namespace,
  lambdas that capture, `DG_Event ev = &f; ev += lambda; ev();`, a call from a replaced function.
  `sys4dc` on the result gives the same sources back; only the replaced functions and the appended
  entries differ in the tables (struct, global, functype, delegate, library tables identical).
- New methods of an existing class: in v12 `S::f` is a method only if S declares it. A class in a
  --source that declares only methods (no member variables, constructor, destructor; not an
  interface) is merged into the project class (`Patch.adds_methods_only` / `merge_methods` in
  `replace_declarations`) instead of replacing it: the merged class keeps the project source, so it
  is not selected and its struct entry and S@2 stay as they are. Methods already declared are not
  added twice. A body inside such a class is an error (the merged class is not compiled; bodies go
  outside: `int S::f(...) { ... }`). Default access of the appended part follows `class`/`struct`
  (private is not enforced in v11+ anyway). The AIN function table has no struct field: a method is
  only its name `S@f`.
- `&f` as a delegate value: the type checker wraps it in a cast to the delegate type
  (`(void())&f`), which `compile_delegate_value` did not accept. Now the cast is unwrapped
  (`PUSH -1; PUSH f; DG_NEW_FROM_METHOD`, the same as the original code, e.g.
  `SetOnClickEvent(&RAccelGearClick)` in QuestMapFrame@Init). k37: match +16, fail 462 -> 441.
- New globals: `rebuild_globals` (a selected source with non-const globals, or --globals) rebuilds
  the whole global initializer from the decompiled project, which fails on v12 (array `Alloc`).
  Now a clear error for v11+; constants (`const int X = 1;`) work.
- Editor (jaf-editor): new-function patches `patches/new__<name>.jaf` with the second line
  `// jaf-editor-kind: new`; listed after the decompiled functions (id = number of functions + k);
  checks always include all new-function patches.

## `?.` / `??` through member variables (2026-11-25 night, k43)

- `x?...m ?? d`, m a member variable (`member_null_cond`; spine_null_cond itself still does not go
  through member variables, so a plain `x?.m` is unchanged): compile_option ends with compile_slot
  of the member under the hole; a number is (object, member) tested again with `DUP_U2` (slots 2),
  an object or a string is read (`REF`) and tested with `DUP` (slots 1); as the receiver of a call
  an object member is (object, 0) and not tested. `??`: the number default goes to the rvalue
  temporary and the joined reference is read with `REF`; a string default to a `ref string`
  temporary, then `A_REF`; an object default is pushed. compile_object accepts `a ?? b`; a struct
  return of `x?.m ?? v` (v an lvalue) is copied (`A_REF`).
- Receiver chains: `spine_null_cond` goes through member variables that are receivers of a call
  (`spine_null_cond_receiver`) and through the Array library (receiver = first argument):
  `list?.Empty() ?? true`, `x?.m.P ?? d`.
- The rvalue temporary is now named `<dummy : 右辺値参照化用>` like the original compiler's:
  BlockEval recognizes the scalar `?? d` reference shape by the substring 右辺 in the name, so
  sys4c output with `<dummy : rvalue>` did not decompile (fixpoint: differ 48 -> 20).
- k37 -> k43: match 29560 -> 29608, fail 441 -> 376 (hand-written: 62 -> 36), no function worse
  (`devtools/cmpdelta.py`). fixpoint 259 same / 20 differ / 13 structure / 49 ambiguous.
  Engine test (outputs/patch-newfunc-20261125/native/nftest2.jaf): null and non-null cases pass.
- Left: `(T)x?...`, assignments through `?.`, `a ?? b ?? c`, `Split().At(i) ?? "s"`,
  `E::Parse(x) ?? NULL` (type error), object `a ?? b` without `?.`.

## `?.` / `??`, round 2 (2026-11-25 night, k57)

- String.hll declares `array Split(...)` (no element type): `subst_hll_param` treats the HLLParam of
  a String receiver as string. An Array method on an array that a call returned by value gets an
  rvalue temporary (`insert_rvalue_ref` in typeAnalysis): `s.Split(..).At(0)` as in the original
  (39 DIFF -> match, beyond `??`).
- `E::Parse(x) ?? d`: the call returns (value, flag). `is_referenceable (r ?? v)` = is_referenceable r
  (v gets a temporary), so `ref T x = a.At(i) ?? d;` type-checks; compile_null_coalesce
  `~as_object` (from compile_object) leaves a string as the reference (no A_REF).
- `T(e)?...` with T a class: POP the vtable offset, then the member / call on the object; a
  virtual first call stays unsupported (the original calls it through the cast's offset).
  `(opt.P = v) ?? v` with a struct v: the null path copies v (A_REF); the statement drops with DELETE.
- `(x?...m = v) ?? d` (member variable, number): (object, member), value, ASSIGN.
- `(a ?? b) ?? d` with b an option: `compile_option_coalesce` (the option of a, else of b; PUSH 0
  as the flag on the value path). Array/String/Int/Float library calls are receiver chains.
  `return x?.m ?? NULL` for a `ref int`. The number rvalue temporary is not made for a NULL default.
- k57: match=29710 fail=295, `?.`/`??` fails 98 -> 19, worse=0 (also the old CreateMotionNameList).
  Engine test nftest3.jaf: 17/17. Left: virtual call on a class cast, `x?` as an object,
  `(Parse(x) ?? NULL) !== NULL`, object `a ?? b` without `?.`, `p <- NULL`.

## Hand-written reference counting; RSatella* (2026-11-25 night, k61)

- Builtins `__sp_inc(h)` (expression: h; DUP; SP_INC; statement: h; SP_INC) and `__delete(h)`
  (h; DELETE), Bytecode.builtin RefInc / RefRelease, resolved by name like `assert`. sys4dc emits
  them (Ast callable `Intrinsic`): `DUP; SP_INC` that is not before RETURN or `PUSH -1; NOTE` (the
  only two places where the original compiler writes it, counted over the whole AIN), and DELETE of
  an int variable or an arithmetic result (the compiler deletes only objects and strings); the int
  check comes before the "discardable" one. Before, both were dropped silently: RKitePunch,
  RSatellaCast, RTimeHasRewind, RTimeExtend now show `__delete(...)`.
- `int(new S(args))`: NEW without the temporary (the int owns the object; VariableAlloc skips the
  dummy). `a == b` / `a != b` on two objects: EQUALE / NOTE on the handles (hand-written code).
- sys4dc keeps the declaration of a constructor (@0) that it folds into member initializers
  (process_generated_constructors), so `new S()` finds it (14 FAIL -> compile in the corpus).
- out.jam: RSatellaClearLoans / Record / Transfer rewritten without a run-time member index (14
  branches / unrolled / `?:` chain in the compiler's shape) and with compiler-style increments and
  local initialization; all three decompile and compare MATCH/EQUIV (outputs/rsatella-20261125).
  The AIN then has 0 undecompilable functions.
- k61: match=29719 fail=281, worse=0; fixpoint 260 same / 20 differ.

## Normalization of the AIN (2026-11-27, k66; outputs/normalize-20261127)

The functions that do not round-trip are replaced by the code sys4c compiles from their decompiled
source and written back into out.jam (chained offline rounds, `round2.sh`). Fixes found on the way:

- codegen12: index of an array of interfaces doubled (`a; i; PUSH 2; MUL`, constant `PUSH 2n`), in
  subscripts and foreach (wrong code before). `x?...At(i) ?? d` with At returning a reference to a
  number: the chain keeps (page, slot) and tests it with DUP_U2, the default goes into its temporary,
  REF after the join (the stack was unbalanced before). `if ((x = T(e)) == NULL)`: `!= NULL` with the
  branch inverted, as the original (60 functions exact). Each lambda of a statement compiled once (the
  receiver of a library method is also its first argument). `__sp_inc(int(x.f()))`: the int keeps a
  reference of its own. SYS4C_STRICT_HANDLES: `int(<call result>)` is refused (ownership that JAF does
  not show; used when normalizing hand-written functions).
- VariableAlloc: the temporary of an Array element that is an interface has the interface type (two
  slots), not `ref interface` (Ain.write fails); HLL temporaries named `<dummy : Xの戻り値>`.
- TypeAnalysis / TypeRules: `S(n)` of an int is referenceable (a handle passed as it is); a number
  receiver of a library call that is not a variable (`round.Value.String()`) gets a temporary.
- Verify12: an empty `if (c) {}` (a conditional jump to the next instruction) compares equal with
  either jump and with the comparison negated; normalize runs it after pass1/pass2.
- sys4dc: `insert_option` marks only the first occurrence of the tested object (`v?.f(v.g())`, was
  `v?.f(v?.g())`); `DUP; SP_INC; RETURN` in a function that returns int is `__sp_inc` (hand-written
  ownership).
- Ain.write: the error names the function and the variable.
- k66: match=29900 diff=590 fail=250 (fail 265 -> 250, the new DIFFs are compilable now); worse=0.
- Later the same day: codegen12 `x?.N.String()` (a number receiver in a temporary, the receiver chain
  starting at the tested object on the stack): the value first, then `PUSHLOCALPAGE; SWAP; PUSH v; SWAP;
  ASSIGN` (was slot first: the object on the stack was not used). `x?.P ?? NULL` / `?? -1` with P an
  interface: the getter first, the default (-1, 0) after it, `?? -1` drops the vtable offset (the paths
  left 1 and 2 slots). sys4dc find_handle_classes: the class of a returned handle is seen through
  `DUP; SP_INC` and through sys4c's `PUSHLOCALPAGE; SWAP; PUSH v; SWAP; ASSIGN` of a <dummy>
  (RSatellaRecord was not decompiled once RSatellaGroup returned `__sp_inc(...)`).
- k68: match=29901 diff=588 fail=250, worse=0; editor base n8 diff=565 (the two editor functions
  OK/REL), worse=0. The AIN after the chain (u0 563 -> u1 52 -> u2 8 -> u3 0): editor 0 DIFF, 0 not
  decompiled, 249 unsupported. Deployed 11-27 12:46 (game AIN 89711086, clean base 60ab9ae9).

## Causes of DIFF (2026-11-26, k64; outputs/diff-causes-20261126)

Editor base 776 -> 607 DIFF (after the editor's refresh), corpus 774 -> 605; worse = 0 at every step.

- vtable_slots: a class whose vtable is filled in its constructor S@0 (no S@2): NewMarkView (40).
- Array literals take the type of their target (TypeAnalysis.retype_array_literal: argument,
  return, initializer, assignment, `??` rhs, `?:` branches): `[this]` for array@ref S is code 21
  and no A_REF; `[0, 1]` for array@enum is code 92; `[]` gets a real type. sys4dc: the elements
  of a literal for array@enum print as enum constants (`foreach (n : [K::A, K::B])`), since a
  foreach literal has no target.
- Array.ShallowCopy on array@S returns array@ref S (the Where after it uses code 21).
- `c ? obj.Prop : x` (then-branch property: obj; PUSH 0; JUMP M ... M: getter) also when x is a
  property and for string properties (BattlePlayer@Hp::get, BattleLog@TargetName::get).
- `(a?.b = v) ?? v` (sys4dc's spelling of `a?.b = v;`): the second v reuses the temporaries of
  the first (VariableAlloc), released once (compile_dummy_ref).
- Event accessors: the `slot; REF; DG_PLUSA; POP` shape only for `this.<E> += value`; one that
  forwards to another object's event is an ordinary delegate assignment.
- Compare (Verify12, equivalences, `equiv` tier): CALLHLL type operand 0 vs -1 for a library
  function with no hll_param; an unreachable default return at the end; initializations of
  non-parameter locals to 0 / 0.0 / "" at function entry where no jump leads (tested in the real
  engine: every call starts with default locals, also a recursive one). New retry style
  `ternary_ifnz_style` (`c; IFNZ T; b; JUMP E; T: a`), compare mode only.
- What is left (607): 211 tool code; 70 stack-kept values (`_stN`); 40 call chains without
  temporaries (DUP; CALLMETHOD; SWAP; DELETE); 35 hand-edited with out-of-order labels; 251 long
  tail, mostly hand-written as far as looked at (strings built on the stack, conditions inserted
  by hand, local numbering, member initializer order).

## v12 code shapes learned on 2026-11-24 (all in codegen12.ml)

- Property set `obj.P = v`: `obj; PUSH setter; v; DUP_X2; [A_REF for string]; CALLMETHOD 1; pop`.
  Object-typed property: the setter gets a copy (`A_REF` after an lvalue or a temporary).
  Compound `obj.P op= v`: `obj; PUSH 0; DUP2; POP; PUSH setter; DUP_X2; POP; SWAP; POP;
  PUSH getter; CALLMETHOD 0; v; op; DUP_X2; CALLMETHOD 1` (sys4dc now prints `op=`).
- `a <- b` (objects): `slot; DUP2; REF; b; SWAP; DELETE; ASSIGN; SP_INC`; in a generated
  accessor `slot; DUP2; REF; DELETE; b; ASSIGN; SP_INC`. Interfaces use R_ASSIGN with
  `DUP_X2; POP; DUP_X2; POP; DELETE` before it.
- Declarations: `ref S x = e` -> `slot; DUP2; REF; DELETE; e; ASSIGN; SP_INC`; `ref S x;` is a
  `.LOCALDELETE` (sys4dc now prints it: first use of the variable); `S x;` -> `.LOCALCREATE`;
  `S x = e` -> LOCALCREATE without its last two POPs, then `REF; e; [A_REF]; SR_ASSIGN; DELETE`
  (sys4dc prints two statements; compile_block joins them); arrays: `REF; CALLHLL Array Free t`,
  with initializer `REF; e; X_SET; DELETE`; `string s;` assigns ""; delegates `DG_NEW; DG_ASSIGN`.
  The temporaries of the initializer are deleted before the last POP/DELETE of a declaration,
  after it for an expression statement.
- Temporaries (`<dummy ...>`): for calls that return `ref` objects/strings/arrays (one slot,
  `.STACK_LOCALASSIGN`), interfaces and `ref` scalars (two slots, `R_ASSIGN` form), `new`, values
  passed by reference (RvalueRef), by-value results returned by reference. Numbered in evaluation
  order; deleted at the end of the statement in pre-order of the expression tree.
- Blocks release their temporaries again at their end; `break`/`continue` and the end of a
  switch release what was allocated in the loop/switch; `if` releases the temporaries of its
  condition on both paths; foreach releases its container and the temporaries of the array
  expression at its end; local arrays are freed (Array.Free) at the end of their block.
- foreach: variables in the order index, element (`wrap<T>`), container; the index is allocated
  before the temporaries of the array expression.
- Lambdas: all lambdas of a statement are emitted before its code, each behind a JUMP; no default
  return; variables of the enclosing functions through `PUSHLOCALPAGE; X_GETENV...`; the bound
  object is `this` in a method and -1 in a function. Delegate value: `obj; PUSH fn;
  DG_NEW_FROM_METHOD`; hll_func parameter: `obj; PUSH fn`; `dg.Set("name")`: `PUSH -1; SWAP;
  DG_STR_TO_METHOD type`. Delegate call: `dg; args; DG_CALLBEGIN t; L: DG_CALL t END; JUMP L`.
- `for` in unoptimized code has `JUMP test` twice after the increment.
- `int op float`: implicit conversion of the left operand is `a; b; SWAP; ITOF; SWAP`; a cast in
  the source is `a; ITOF; b` (sys4dc keeps the cast as `float(a)`; PSEUDO_IMPLICIT_ITOF).
- Options (`x?`): value slots then a flag (0 / -1). `lv?.M()`: `slot; DUP2; REF; PUSH -1; EQUALE;
  IFNZ null; REF|REFREF; call...; PUSH 0; JUMP end; null: POP; POP; PUSH -1...; end:`.
  `opt ?? d`: `PUSH -1; EQUALE; IFZ have; POP...; d; have:`; in `opt.Prop ?? d` the getter is
  called in the `have` branch.
- HLL overloads (Math.Min int/float) are selected by argument types.
- Casts: `T(e)` is `e (object); X_ICAST T`, which leaves (object, vtable offset, flag).
  As an interface value: `PUSH -1; EQUALE; IFNZ n; JUMP e; n: POP; POP; PUSH -1; PUSH 0; e:`;
  as an object: `...IFNZ n; POP; JUMP e; n: POP; POP; PUSH -1; e:`.
  `x = T(e)` declares x (jaf kind CastVar, AIN type 89 = interface value, also for a class;
  two slots): `cast; POP; PUSHLOCALPAGE; DUP_X2; POP; PUSH x; DUP_X2; POP; R_ASSIGN; POP; DUP;
  SP_INC`. A method on such a variable: `slot; REFREF`, then `.PUSHVMETHOD` or `POP; PUSH fn`.
  `T x = T(e)` is the same kind of variable.
- `if ((x = T(e)) != NULL)`: the temporaries are released where x is NULL, x and the
  temporaries after the `then` part; with `== NULL` nothing is released.
- Option chains in general: each `x?` is an exit of the chain; the exits are written after it,
  the last test first (see compile_option). `opt.Prop ?? d` calls the getter in the `have`
  branch on (object, 0). An option used as an object or an interface value is the value or NULL.
- `x?.<Event> += f` on a call result: (object, member index) then a flag; the delegate
  operation only if there is a value.
- Array literal: built with Array.Free / PushBack in a local array (`<dummy : new array>`),
  freed at the end of the statement; `array@T x = [...]` builds it in x.
- foreach_r: index = Numof; `DEC; index >= 0`.
- Lambda `x => e` (one `return e;` or one expression statement): no default return and no
  release of temporaries; a lambda with a block has the default return.
- `c ? variable : value` and `c ? obj.Prop : value`: the slot / (object, 0) is pushed in the
  branch and the REF / getter call is shared after it.
- A method on a by-value object that a call returned: the object is kept in a temporary
  (`【 . 】の左辺`), allocated before the temporaries of the arguments.
- Variables of a patched function get name2 = name (empty for the second slot).
- A character of a string: `s[i]` is `<string object>; i; C_REF`, `s[i] = c;` is
  `<string object>; i; c; C_ASSIGN; POP` (no (page, slot) reference to a character).

Copies of the dev scripts are in `devtools/` (they use absolute paths of this machine).

## foreach over an untyped HLL array (2026-11-28, unsupported-20261128 hll_param)

- An AIN v12 HLL declaration has only the data type, so FileOperation.GetFileList / GetFileListWithSubFolder /
  GetFolderList return `array` (Array HLLParam in sys4c). The original compiler kept that type for
  the call itself (`GetFileList(p).Where(f)` calls Where with type 74), but a foreach over the
  call has a `ref array<string>` container, a `wrap<string>` variable and `CALLHLL Array Numof 12`:
  the element type is not in the expression.
- New syntax `foreach (T var[, index] : array)`: the declared T is the element type when the array's
  is hll_param (TypeAnalysis.visit_foreach_vars retypes the array expression, so the container is
  ref array@T); for a typed array T must match. sys4dc prints T only when the array is the
  `array` of an HLL function (not String) or an Array function on one (CodeGen.elem_type_unknown).
- The 10 FileOperation foreach loops of the debug / elkeditor / sealtool tools: FAIL -> OK.
  The menhir conflicts are the same as before (parser.conflicts unchanged).

## The 249 unsupported functions, first merge (2026-11-28, outputs/unsupported-20261128)

The editor's round trip had 0 DIFF and 249 FAIL (sys4c refused the decompiled source). They were split
into 12 packages, each worked in its own copy of this tree (try.sh: full round trip against a snapshot
of the editor project, worse must stay 0). Six packages merged (subscript, hll_param, assert, generic,
lvalue, iface_other): FAIL 249 -> 124, 108 OK + 12 REL, 5 DIFF (CGridView@Draw, CEmitterTimeLine@OnEndDrag,
CEnqueteItemManager@SetEnable, SceneTitle@0, SkillEffectExecuter@InnerProcess), worse 0.

- assert: `cond; <release of its temporaries>; S_PUSH text; S_PUSH file; PUSH line; ASSERT`. The text
  is the statement as the original compiler tokenized it (token-spaced, macros not expanded). sys4dc
  prints `assert(cond, "text", "file", line)`; sys4c reads four comma operands as these operands and
  requires literals for the last three (the old one-operand form still makes them). Functions with an
  assert are OK only with a project decompiled by this sys4dc.
- Strings: `s[i]` / `s[i] = c` only on a string in a variable, member or temporary (one returned by
  value is refused: no DELETE, a discarded copy).
- `x?...m` as an object (m a member variable of class/array type): the object or NULL; `x?.a.b` and
  `x?.a[i]` (an option member as the object of a further access) are refused.
- Overloads: a class argument matches an interface parameter only if the class implements it; a
  foreach variable (wrap<ref S>, wrap<T>) is its element in both overload passes.
- `S(e) ==/!=/===/!== NULL` (S a class, e an interface): `e; X_ICAST S; POP; POP; PUSH -1; NOTE`
  (`NOT` for ==); not for S(n) of an int handle. `a === b` with an interface: the objects.
- `foreach (T x : arr)` with a typed arr: T must be exactly the element type.
- sys4dc: a while loop whose loop variable is R_ASSIGNed (rebound) in the body is not a foreach.
- Interface details (iface_other): `c ? var : NULL` for a class variable without a temporary,
  virtual methods on `T(e)?` through the vtable offset of X_ICAST, wrap<interface> foreach variables,
  generic method instances (`M<T>`) and constructors take a cast variable as its object slot.
- lvalue: a call that returns a reference is an lvalue (`a.EmplaceBack() = v`); `x <- S(e)`;
  `ref array@T x = [...]` keeps the literal's temporary array (`ASSIGN; SP_INC`);
  `E::Parse(s) ?? NULL` is a reference (value in a temporary, or NULL).

## The 249 unsupported functions: iface_value (2026-11-28)

Package iface_value (55 functions with "interface value X") on the merged tree: all OK/REL. Editor base
(decompiled again): FAIL 124 -> 107, DIFF 5 -> 1 (SceneTitle@0 left), worse 0; corpus k71: fail 125 -> 108,
diff 593 -> 522, worse 0 against k69.

- Interface values: an element of an array of interfaces (`a; 2i; REFREF`), a wrap<interface> foreach
  variable (`slot; REFREF; REFREF`), `c ? a : b` (IFZ form; the IFNZ form when ternary_ifnz_style),
  `c ? obj.Prop : b` with an interface getter: `c; IFZ F; obj; PUSH 0; JUMP M; F: b; JUMP E; M: getter;
  E:` (the temporaries of b are allocated first, VariableAlloc.is_then_property).
- `iface.Prop op= v`: `(obj, offset); DUP2; setter from the table; DUP_X2; POP; SWAP; getter from the
  table; CALLMETHOD 0; v; op; DUP_X2; CALLMETHOD 1`; sys4dc recognizes the DUP2 form and marks the
  getter call. `(x?.Prop op= v) ?? d` with x an interface: the option, `IFNZ null`, the same code,
  `JUMP end; null: POP; POP; d` (CDebugSelectFile@KeyPressEvent / MouseWheelEvent, CEnqueteView@Scroll).
- `x op= v` with x an int and v a float: `(page, slot); v; DUP_X2; POP; SWAP; DUP_X2; SWAP; DUP_X2;
  REF; ITOF; SWAP; F_op; FTOI; ASSIGN`, i.e. x = int(float(x) op v) (sys4dc reads it back).
- An int variable passed to a bool setter parameter: `v; ITOB`.
- sys4dc: `x?.M();` with a value dropped by `POP; POP` gets the `?` of x on the call.
- Verify12.strip_releases (the REL comparison): a jump to a release that is stripped goes to the next
  kept instruction (SkillEffectExecuter@InnerProcess: one version releases a temporary at the end of
  the loop body, the other does not).

## The 249 unsupported functions: undefined (2026-11-28)

Package undefined (21 functions, "Undefined variable: X"): 12 OK, 1 REL, 8 DIFF (hand-written mod code:
SceneTitle@Run, SceneBattle@CheckEndBattle, AegisEffectViewGroup@OnAdd, SceneBattleInformation@Run,
BattleHpBar@RunNumberMotion, SelectorFocusCardCollection@Run, PlayerAttackDamageCalculator@
CalcSpecificAegisEffect, AmsShieldCut: a call result kept in a temporary, lambda code placed
elsewhere, other local numbering, earlier releases; for the normalization). Editor base FAIL 107 -> 86,
worse 0; corpus k72 fail 108 -> 87, worse 0 against k71.

- `E@String(x)` (the function the v11+ compiler generates for an enum E) is printed and declared by its
  AIN name; parser: a prototype `T E@String(E value);`.
- sys4dc: delegate/functype parameter types compared by what the type variables resolve to (event
  accessors `E::add`); the methods that the class must declare although they are not decompiled
  (no code, or a lambda called directly by hand-written bytecode); a patched AIN that ends a file
  more than once (functions appended after the last file) gives one file; a method of another class
  called on an object in hand-written code is `S(int(obj))`; `S(int(this))` uses the getter for this.
- for-init and foreach variables are visible to the end of the enclosing block (TypeAnalysis already
  did this for the for-init declaration; foreach now too, in the Jaf visitor): the original compiler
  lets the index of a foreach be used after the loop (AssistantButtonCollection@Init). sys4dc turns
  a for-init declaration that is used outside its scope into an assignment, and prints a local that
  is declared where an outer variable of the same name is still used as `name_N`
  (Transform.rename_shadowing_vars; only that function in Rance 10).

## The 249 unsupported functions: delegate (2026-11-28)

Package delegate (31 functions): 25 OK, 1 REL, 2 DIFF. Editor base FAIL 86 -> 55, worse 0; corpus k73
fail 87 -> 54, worse 0 against k72.

- The getter of a delegate property returns `ref delegate` (one slot, released like an object; a call
  `this.Prop(args)` goes through it; `return` of it is REF; DUP; SP_INC); a delegate property setter
  gets a copy (`value; A_REF; DUP_X2; CALLMETHOD 1`); `this.P.Clear()` keeps no temporary of the
  getter (`Empty()` does).
- AIN v11+: a delegate value converts to another delegate type with the same signature, with no code
  (DG_Event as FTConfigView); a method converts to the delegate of the other arm of `c ? m : dg`
  (`c; IFZ L; obj; PUSH 0; JUMP M; L: dg; JUMP E; M: POP; PUSH f; DG_NEW_FROM_METHOD; E:`); an
  overloaded method takes the overload with the delegate's signature; the name of a function as a
  delegate (`DG_Event fn = name;`): `name; PUSH -1; SWAP; DG_STR_TO_METHOD t; DG_NEW_FROM_METHOD`.
- An array argument does not match an hll_func parameter (`a.Erase(b)` is Erase(ref array)).
- sys4dc keeps the declared delegate types of variables (Type.pending_delegates, set after loading).
- Known wrong decompilation, not fixed: enquate::detail::CEnqueteView@ClickSendButton is
  `this.Activity?.GetButton("SYS_...")?.Enable = false` in the original (the result of GetButton is
  null-checked too), sys4dc prints one `?.`. The other `?.F(...).P = v` chains of the game have no such
  test. Excluded from the normalization (outputs/normalize-20261127/exclude3.txt) until sys4dc keeps
  the inner option (BasicBlock merge rules).

## The 249 unsupported functions: misc (2026-11-28)

Package misc (21 functions): all compile, 9 OK, 1 REL, 11 DIFF (hand-written mod code, except
PlayerCardCollection@ForeachOrganization). Editor base FAIL 55 -> 36, worse 0; corpus k75 fail 54 -> 36,
worse 0 against k73 (a first k74 had 4 worse, see the ref-assign rule below).

- Objects and arrays compared with an int by ==/!=: the handle (`g_party != -1` in RPPClean); by <, >,
  <=, >= sys4dc prints `int(e)` (also for an array; sys4c takes `int(<array>)` as its handle, refused
  under SYS4C_STRICT_HANDLES like `int(<object>)`; フラグ確認 compares an array that a method returns
  with a number).
- `bool % n` (hand-written code keeps an int in a bool member); a number added to a bool in sys4dc is
  an int literal; a lambda that returns an object as its bool returns the handle.
- Overloads: NULL is not a number or a string (Init(NULL, i) takes Init(ref S, int)).
- `c ? this.M : NULL` for a delegate; `x?.f() ?? []` gives the literal the type of the left side;
  `++a, ++b` as statements; a getter-only property returning `ref S` assigned to: the object.
- `return c;` (int constant) right after a return in the same block cannot be reached: not type
  checked, compiled as it is (`PUSH c; RETURN`; hand-written `return "x"; return -1;`).
- `return x = [];` (x an array member): `x; DUP; CALLHLL Array Free; A_REF; RETURN`.
- sys4dc: an int constant passed to an overloaded library function keeps its `int(...)` (Math.Min);
  `a[i] = new S` with a plain ASSIGN over the old object (`DUP2; REF; DELETE; NEW S; ASSIGN`) is
  `a[i] <- new S`, only for an element or a member (a variable that holds an object by value stays
  `x = new S`; with it, 4 corpus functions became "expected ref ref S").
- Not matched yet: PlayerCardCollection@ForeachOrganization (original code: `foreach (c :
  x?.f() ?? [])` with f returning an array by value keeps it in a 右辺値参照化用 temporary, releases the
  At() temporary in the null branch, and sets the container with SP_INC after the join). Excluded
  from the normalization (normalize-20261127/exclude3.txt) with CEnqueteView@ClickSendButton.

## The 249 unsupported functions: cond_obj (2026-11-28)

Package cond_obj (11 functions, 12 entries): all compile, 10 OK, 2 REL. Editor base (decompiled
again) FAIL 36 -> 24, DIFF 22, worse 0; corpus k76 fail 36 -> 24, worse 0 against k75 (4 DIFF -> OK).

`c ? a : b` of objects (Codegen12.compile_object_ternary), as the original compiler writes it:
- a and b variables: the slot is chosen, then loaded: `c; IFZ F; slot a; JUMP E; F: slot b; E: REF`
  (elkeditor::detail::CEmitter@DragMark::set).
- a a variable, b a value: `c; IFZ F; slot a; JUMP M; F: b; JUMP E; M: REF; E:`
  (elkeditor::detail::CEmitterProperty@SetEnable).
- a `obj.P`, P a property whose getter returns a reference to an object (Jaf.object_property_getter):
  the getter is called after b and both branches are copies:
  `c; IFZ F; obj; PUSH 0; JUMP M; F: b; A_REF; JUMP E; M: getter; A_REF; E:`; its temporary is
  allocated after the ones of b (VariableAlloc) and released first, the ones of obj last
  (PlayerDetailCardList@InitCardParts). `ref S x = c ? obj.P : b` refers to a temporary.
- otherwise `c; IFZ F; a; JUMP E; F: b; E:`; the temporaries of b are released before the ones of a
  (parts::detail::CPartsTimeLineItem@BuildGridBase; of numbers a first).
- Passed or returned by value (compile_object_copy): when one branch is a variable and the other a
  value of its own or NULL, each branch makes its value (the variable with A_REF).
- `c ? a : NULL` / `c ? a : b` of two references is referenceable for arrays too.
- spine_has_null_cond / receiver_has_null_cond moved from VariableAlloc to Jaf.
- sys4dc: `??` binds tighter than `?:` and looser than `||` (as in sys4c's parser), so
  `a ?? (c ? x : y)` keeps its parentheses (the editor project decompiled before this prints
  `(x?.P = c ? A : B) ?? c ? A : B`, which reads as `(... ?? c) ? A : B`: DIFF until it is
  decompiled again).

## The 249 unsupported functions: option (2026-11-28)

Package option (22 functions, 23 entries, plus CardApView@Set from assert): all compile, 7 OK, 16 DIFF (hand-written
mod code: Ams*, RMagicHandRound, SceneBattle@RUluzeFire, and AvoidanceCalculator@Calc,
BattleProcess@ConvertPlayerSkill, CardApView@Set, PlayerCardCollection@PopStock, which the mod changed).
Editor base (decompiled again) FAIL 24 -> 0, DIFF 38, worse 0; corpus k77 fail 24 -> 0, worse 0 against k76.

- `x?...m` with m a member variable that is an interface, as a value: `IFNZ n; JUMP e; n: POP; POP;
  PUSH -1; PUSH 0; e:` (activity::detail::CActivityWrap@GetUserComponent); compile_option of an
  interface member: DUP2; REF; test; REFREF.
- `x?.P` as an object, x a local or global variable, P a property that returns an object: the getter
  is called after the test (stageeditor::detail::CStageEditor@OnSelectedStage). Not for a member
  `this.m?.P` or a call `f()?.P`: there the getter is in the chain (elkeditor::detail::
  CEmitterProperty@0, `this.m_emitterData?.MoveBezier`; the first version took any simple lvalue and
  made that function DIFF).
- `T(e) ?? NULL` / `T(e) ?? -1`: X_ICAST, then (-1, 0) for NULL, and for a class or `?? -1` the handle
  (elkeditor::detail::CEmitterKey@0, printed `T(T(e) ?? -1).M()`).
- `a ?? b` of two variables that hold objects: the reference of a tested on its value, else the one of
  b, then REF (modelviewer::detail::CMotionTextureAnimeData@GetTextureIndex).
- `x?...m ?? d` with m an interface: d as an interface value.
- `e ?? d`, e a number or a string with one `x?` that is not the start of a receiver chain (x a
  variable that holds an object or an interface): `x; PUSH -1; EQUALE; IFZ have; d; JUMP end; have: e
  with x; end:` (activityeditor::detail::CPropertyCore@Name, `F(this.Activity?.Handle, n) ?? ""`).
- `x?.<Event> += f` with x a variable: tested as (page, slot) (ScrollBase@SetScrollBar).
- sys4dc, BasicBlock.null_coalesce: `a ?? b` only when a uses the tested object. Hand-written bytecode
  also compares a value with -1 and drops it (`v; idx; PUSH -1; EQUALE; IFNZ L; PUSH 1; ADD; L:`):
  that is `idx == -1 ? v : v + 1` (BattleProcess@ConvertPlayerSkill, AvoidanceCalculator@Calc; before,
  sys4dc printed `v + 1 ?? v`, which is wrong).
- sys4dc, Transform.hoist_named_dummy_assignments: the assignments to named temporaries and reference
  variables are hoisted in the order of evaluation, also out of the arguments of a call (after loads of
  variables and constants that the assignment does not change), out of `x <- (y <- e)`, and in a
  statement that is not in a block (`f(x <- g())` -> `x <- g(); f(x);`).

## The three original functions that were DIFF (2026-11-28)

Which code is original: the same functions in two older AINs (Rance10.zip/Rance10, February 2026, and
Rance10_CN, May 2026) were compared with the current one (alice `ain dump -c --no-macros`), and the
whole compiled code of a function with outputs/unsupported-20261128/fnfull.py (sys4c patch --source on
the base, both dumps diffed; the round trip shows only the first difference).

- enquate::detail::CEnqueteView@ClickSendButton (unchanged in all three AINs): now OK. sys4dc,
  BasicBlock.chained_nullable_fat_value: when the inner marker `Option e` is the null check of an
  interface value e made from obj (not obj itself), the value keeps it: `this.Activity?.GetButton(
  "SYS_...")?.Enable = false` (before: one `?.`, and sys4c then leaves out the test of GetButton's
  result). Not for a second check of obj itself (`this.m_leader?.Index ?? -1`, printed `??.` by the
  first version) or a reference to an object (`Leader?.State.IsCritical`, State returning `ref S`,
  which the compiler checks without a `?`). Only this line of the project changes.
- PlayerCardCollection@ForeachOrganization (unchanged in all three): now OK. `foreach (c : x?.f() ??
  [])`, f returning an array by value, is a reference to the array of either side: `x?.f(); PUSH -1;
  EQUALE; IFZ have; DELETE; []; <release the temporaries of x?.f()>; JUMP end; have: <the array in a
  右辺値参照化用 temporary>; end:`, the container takes it with SP_INC, the statement releases the
  temporary; after the loop the container, the temporary, the literal, then the temporaries of
  x?.f() (VariableAlloc allocates the temporary after the literal; Codegen12.compile_foreach_coalesce).
  The only foreach over `??` in the project.
- SceneTitle@0: stays DIFF, to be normalized. The title path `成就判定("...") == 0 ? "Game/Title/
  SceneTitle" : "..." + "%d" % ...` and a release of local 1 are mod code (not in the two older AINs);
  the mod's ternary (`base; c; == 0; IFNZ end; ...; S_ADD; end:`) has no source that compiles to it.
  The one original difference: `this.m_newMarkChapter3.Init(["Chapter3"])` (m_newMarkChapter3 an
  object held by value, its temporary named `new array<string>`) is not freed after the statement in
  the original, while the same call on `ref NewMarkView m_newMarkView` (TextButton@Init, `new array`)
  and every other array literal argument is; the callee gets a copy (A_REF), so freeing it after the
  statement changes nothing. One case in the AIN: no rule.

Editor base (decompiled again) DIFF 38 -> 36, FAIL 0, worse 0; corpus k78 worse 0 against k77 (6 functions better, among them 4 original functions with the same `?.` pattern).

## The normalization redone (2026-11-28 night)

The 11-27 normalization compiled sources that the sys4dc of that day misread. Decompiling the AIN
before it (normalize-20261127/s0, 3ad162d5) and the deployed base with the same (11-28) sys4dc shows 93
functions that read differently; 35 of them round-trip exactly from the original bytecode with the
11-28 tools, so the 11-27 code changed their behavior: 26 lost a `?.` test (EnemyView@ChangeImage,
SaveObjectView@FadeIn / SetSortedIndex, PlayerCardFlipView@Flip, advengine CADVEngine x3, enquate and
editor tools), Ｔ生成支援状态 merged shadowed variables (`abc_1` -> `abc` in the 库乌 HP sync), 4 tool
functions got `a ?? c ? x : y` (statements, value discarded). The function table also changed: 16
structs got a constructor with parameters as their constructor (SceneBattle, SceneTitle,
SceneSimpleBattleInfo, ...; the original compiler registers only a constructor without parameters,
which the VM calls itself), SceneSimpleBattleInfo@0 took delegate 22 (FTConfigView) for 1077
(DG_Event), 3 delegate property setters lost the index of `ref delegate`. Audit:
outputs/unsupported-20261128/audit-normalize-1127.

Redone from t0 (normalize-20261127/chain6.sh, rounds x0..x5; x5 = the strict round, loose rounds, then
FoodTicketTargetFinder::Find and フラグ确认 without SYS4C_STRICT_HANDLES, both checked by hand: the
original returns or compares the handle of what the call returned and never releases it). x5: DIFF 0,
FAIL 0. With the same sys4dc, 50 functions read differently from t0: all reviewed, layout only (an
empty `if` with the condition negated, goto/continue/else-if, a default value written out, `S v = a[i]`
as `S v = new S; v = a[i]`, a declaration moved, `x.P += s` as `x.P = x.P + s`, no-op expression
statements); Ｔ友方卡牌生成 and Ｔ作战环节Ａ have the same statements in the same order, フラグ确认 (7910
statements) differs in 4: a default value, `!0`/`1`, one empty `if` negated. Tables: the same as t0
except the functions (new code, lambdas) and the switch tables of the new code; 2 declared types
corrected (LeaderState@IsTake::get and ０００／测试人员 return a value but were declared void).

Fixed on the way (the audit found them):
- sys4dc, BasicBlock.chained_nullable_fat_value: keeps the inner `?` of an interface value made from
  obj (`a?.f()?.m`); not for obj itself or a reference to an object.
- sys4dc, BlockEval: `iface?.Text += s` (the value passed as a copy, S_ADD) is a compound assignment.
- sys4c: `(x?.P += s) ?? d` for a string property of an interface value (S_ADD; DUP_X2; A_REF).
- sys4dc, TypeAnalysis: the code of sys4c for `a[i] <- new S` (`DUP2; REF; <tmp = NEW S>; SWAP; DELETE;
  ASSIGN; SP_INC`) is `a[i] <- new S` again (a loose round had turned it into `a[i] = new S`, a copy
  into the old object: LeaderCardCollection@Unset).
- sys4c, Patch / Layout: the constructor of a struct is registered only if it has no parameters.
- codegen: `foreach (c : x?.f() ?? [])` as a reference (PlayerCardCollection@ForeachOrganization).

Engine test (normalize-20261127/native, fx_b3/fx_c3/fx_a3): the game AIN before 11-27, the deployed
one and the new final2/Rance10.ain give the same 1,340 lines. The 42 patches compile to the same bytes
with the 11-27 sys4c and the 11-28 one.

## Log

- 2026-11-23: notes created; toolchain installed; M1, M2, first M3 backend, M4a done in one session.
- 2026-11-24: backend widened from 19,170 exact matches to 28,753 equivalent (see M3); comparator
  tiers; decompiler fixes (ref declarations, compound property assignment, explicit float casts,
  patched AINs with lambdas); editor shows the round-trip status of each function. Work tree is
  not committed.
- 2026-11-25: Ｔ生成支援状态 stack fixes in out.jam deployed; editor comment patches, UI rewrite;
  round 6 of hand-written functions (see the section above): 19 -> 8 undecompilable in the
  deployed AIN, enum helper prototypes, option<E> lexing. Work tree is not committed.
- 2026-11-25 evening: SYS4DC_LINT; 44 stack fixes of hand-written bytecode in out.jam (deployed 20:38),
  after which only RSatella* stay undecompilable. Work tree is not committed.
- 2026-11-25 night: new functions and new methods of existing classes in patches; `&f` as a
  delegate value; clear error for new globals on v11+. k37: match=29560 fail=441. Not committed.
- 2026-11-25 night (2): `?.` / `??` through member variables, Array calls and member receivers; the
  rvalue temporary named like the original's. k43: match=29608 fail=376. Not committed.
- 2026-11-25 night (3): `?.` / `??` round 2 (Split typing, Parse ??, ref ??, class casts, member
  assignment, chained ??). k57: match=29710 fail=295. Not committed.
- 2026-11-25 night (4): __sp_inc / __delete, int(new S()), object ==, folded constructors declared;
  RSatella* rewritten in out.jam (not deployed). k61: match=29719 fail=281. Not committed.
- 2026-11-25 night (5): local `T x[n]` declarations (Alloc(n, -1, -1, -1), no Free before, as the
  original): Player/EnemyAttackDamageCalculator@Calc compile (fixpoint same). k62: match=29728 fail=267. Not committed.
- 2026-11-26: causes of DIFF (section above): array literal / ShallowCopy typing, property ternary,
  shared temporaries of `(a?.b = v) ?? v`, forwarding event accessors, compare equivalences.
  k64: match=29825 diff=605 fail=265. Installed in the editor (build of the 42 patches unchanged).
  Not committed.
- 2026-11-27: normalization of the AIN (section above); compiler fixes for interface arrays, `?.At ??`,
  lambdas compiled twice, handle ownership; sys4dc `?.` on the first occurrence. k66: fail=250; then `?.` receiver temporaries, interface `?? -1`, handle class through
  `__sp_inc`; k68 worse=0; the normalized AIN deployed (editor 0 DIFF). Not committed.
- 2026-11-28: first merge of the unsupported-function packages (section above): FAIL 249 -> 124, worse 0. Not committed.
- 2026-11-28: iface_value merged (section above): editor FAIL 124 -> 107, worse 0; k71 worse 0. Not committed.
- 2026-11-28: undefined merged (section above): editor FAIL 107 -> 86, worse 0; k72 worse 0. Not committed.
- 2026-11-28: delegate merged (section above): editor FAIL 86 -> 55, worse 0; k73 worse 0. Not committed.
- 2026-11-28: misc merged (section above): editor FAIL 55 -> 36, worse 0; k75 worse 0. Not committed.
- 2026-11-28: cond_obj merged (section above): editor FAIL 36 -> 24, worse 0; k76 worse 0. Not committed.
- 2026-11-28: option merged (section above): editor FAIL 24 -> 0, worse 0; k77 worse 0. Not committed.
- 2026-11-28: ClickSendButton and ForeachOrganization OK (section above): editor DIFF 38 -> 36, worse 0; k78 worse 0. Not committed.
- 2026-11-28 night: normalization redone from t0 (x5, DIFF 0); compiler/decompiler fixes merge8-11 (section above); deployment waits for the user. Not committed.
- 2026-11-28 23:26: deployed (game AIN d8c882d2, clean 933b6e77, out.jam fa9f7127, editor bin = this build); editor: 0 DIFF, 0 unsupported, 0 not decompiled. Not committed.
