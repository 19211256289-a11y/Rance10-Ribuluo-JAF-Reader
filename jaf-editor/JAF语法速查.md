# JAF 语法速查（兰斯10 / AIN v12）

JAF 是 AliceSoft System4 的脚本语言，**整体是 C 系写法**，最像 C++ / C# / Java 的混合：

- 语句以 `;` 结尾，`{ }` 分块，`//`、`/* */` 是注释；
- `if/while/for/switch` 和运算符都和 C 一样；
- 有类、方法、引用、lambda、委托；
- **没有**指针、`#include`、宏、头文件。

编辑器里看到的源码都是这种写法。拿不准的时候，在左侧「搜索」里找一个原版的用法照着写最稳。

## 和 C 不一样、容易写错的地方

- `string` 是值类型，用 `+` 拼接，用 `==` 比较内容：`if (name == "动荡的兰斯城")`。
- 字符串格式化用 `%`，一次填一个值，可以连写：`"%s=%d" % name % value`（`%d` 整数、`%s` 字符串）。
- 没有指针。对象变量本身就是“句柄”：赋值时两个变量指向同一个对象。
  - `ref T x` 是引用参数，函数里改它会改到调用方的变量；
  - `<-` 让一个引用重新指向别处：`ref int n; n <- a[i];`。
- 局部的类变量声明时就会自动建好对象：`SkillApCost c;` 之后可以直接 `c.Cost = 7;`。
- 整数相除取整；转换写成 `float(x)`、`int(x)`。
- 条件可以直接写整数：`if (tt[8089])` 就是 `!= 0`。
- 方法里访问成员，原版源码都写 `this.m_xxx`，照着写最保险。
- `goto labelN;` 合法：手写汇编改过的函数反编译出来常有这种写法。

## 类型

| 写法 | 说明 |
|---|---|
| `int` `float` `bool` `string` `void` | 基本类型；`true` / `false` |
| `array@int`、`array@string`、`array@int@2` | 数组（`@2` 是二维）；`tt`、`ttx` 就是全局的 `array@int` |
| `ref int`、`ref array@string`、`ref PlayerCard` | 引用（多用于参数） |
| 类名，如 `SkillApCost`、`SceneBattle` | 对象 |
| 枚举，如 `ApState`，值写成 `ApState::Default` | 枚举 |
| `DG_Event`（`delegate void DG_Event(void);`）等 | 委托：可以装好几个函数，调用时依次执行 |
| `option<E>` | 可能为空的值，和 `?.`、`??` 配合使用（少见） |

## 变量、常量

```
int n = 0;
string s = "";
array@int xs = [1, 2, 3];        // 数组字面量
const int TT_MY_FLAG = 8120;     // 常量（补丁里可以新增）
tt[TT_MY_FLAG] = 1;              // MOD 的状态都存在 tt[] / ttx[] 里
```

补丁**已支持在末尾安全追加新全局变量**（支持 `int`/`float`/`bool`/`string`/`array`/自定义结构体与枚举，如 `int g_rCounter = 0; array@int g_rTable[16];`），也继续兼容 `tt[]`、`ttx[]`。

## 运算符

和 C 相同的：

- 算术和自增：`+ - * / %`、`++ --`；
- 复合赋值：`+= -= *= /=`；
- 比较：`== != < > <= >=`；
- 逻辑：`&& || !`；
- 位运算：`& | ^ ~ << >>`；
- 三元：`a ? b : c`。

JAF 特有的：

| 写法 | 含义 |
|---|---|
| `"文本%d" % x` | 字符串格式化 |
| `a <- b` | 引用重新指向 |
| `obj?.F()`、`obj?.P ?? 默认值` | 对象为空时跳过调用 / 取默认值 |
| `&函数名` | 取函数（给委托、按钮回调） |

## 控制流

```
if (a > 0) { ... } else if (a < 0) { ... } else { ... }
while (i < 10) { i++; }
do { ... } while (cond);
for (i = 0; i < n; i++) { ... }
foreach (v : xs) { ... }              // 遍历数组元素
foreach (v, index : xs) { ... }       // 同时拿下标
foreach_r (v : xs) { ... }            // 倒序
switch (id) {
case 1:
	...
	break;
default:
	break;
}
return 0;
```

## 函数

```
int RMyAdd(int a, int b = 10)               // 默认参数
{
	return a + b;
}

void RMyRefs(ref int n, array@int a)       // ref 参数、数组参数
{
	foreach (v : a) {
		n += v;
	}
}

int RMyOv(int a) { return a * 2; }         // 重载：同名不同参数
int RMyOv(string s) { return s.Length(); }
```

- 函数可以互相调用，不用先声明（顺序不限）。
- 在类里**声明过**的才是方法（有 `this`），写成 `返回类型 类名::方法名(...)`：
  ```
  int SceneBattle::MyHelper(int id)
  {
  	return id + 1;
  }
  ```
- 类里没声明的 `类名::函数名` 是这个类的命名空间里的普通函数（没有 `this`），例如原版的 `SkillApCostCalculator::Calc`。
- 属性：类里声明成 `int Cost::get();`、`void Cost::set(int value);`，用的时候直接写 `c.Cost`、`c.Cost = 7`。
- 构造函数和类同名：`new CASColor(200, 200, 200, 255)`。

## 类

工程里的类定义都在编辑器反编译出的 `classes.jaf` 里，例如：

```
class SkillApCost {
public:
	int m_cost;
	SkillApCost();
	int Cost::get();
	void Cost::set(int value);
};
```

给已有的类**加方法**（补丁里）：先写一个只含方法声明的 class，方法体写在类外，详见 README「新函数」：

```
class SceneBattle {
public:
	int RMyHook(int id);
};

int SceneBattle::RMyHook(int id)
{
	return id + 1;
}
```

也支持在「新建补丁」里直接新建自定义 `struct` / `class`（支持默认成员初始值、定长数组、构造/析构函数与方法）、命名 `enum` 与 `delegate`，以及给已有函数新增不同参数列表的重载；为保护旧存档，给游戏**已有**类加成员变量依然禁止。

## lambda 和委托

```
DG_Event ev = &RMyCallback;              // 函数当委托
ev += () => void {                        // 再加一个 lambda
	tt[100] += k;                        // lambda 可以用外面的参数、局部变量
};
ev();                                      // 依次调用两个

int pos = xs.Find((int v) => bool { return v == 3; });
Scenes::RunIScene((ref SceneStack ss) => IScene {
	return new SceneQuestMapGetCardDialog(ss, id);
});
button.SetOnClickEvent(&RMyCallback);     // 按钮回调
```

lambda 的写法是 `(参数) => 返回类型 { 函数体 }`。

## 数组和字符串常用操作

| 写法 | 说明 |
|---|---|
| `a.Numof()` | 元素个数 |
| `a[i]` | 取元素 |
| `a.PushBack(x)` | 末尾追加 |
| `a.Erase(i)` | 删除第 i 个 |
| `a.Alloc(n)` | 重新分配（`tt.Alloc(9999, -1, -1, -1)` 是原版初始化 tt 的写法） |
| `a.Find(lambda)` | 查找 |
| `a.Sort()` | 排序 |
| `s.Length()` | 字符串长度 |
| `s.Find("x")` | 字符串查找 |

## 手写汇编里的引用计数（只在 MOD 手写函数里出现）

MOD 有些手写函数把对象句柄存在 `int` 里（例如 `int(AegisEffectGroup(group).m_effects[i])`），并手工管理引用计数：

| 写法 | 意思 |
|---|---|
| `__sp_inc(h)` | 值还是 h，h 指的对象引用计数 +1（让它不被释放） |
| `__delete(h);` | h 指的对象引用计数 −1，到 0 就释放 |
| `int(new S())` | 新建对象并交给这个 int，不再由编译器自动释放，用完要 `__delete` |

改这类函数时，`__sp_inc` 和 `__delete` 必须成对保留，删掉会让对象被提前释放或泄漏。普通代码用不到它们：对象变量、`ref` 变量的引用计数是自动的。

## MOD 里最常见的调用

| 写法 | 说明 |
|---|---|
| `EX_SA2Int("卡牌数据", 卡牌Id, "技能１")`、`EX_IA2Int("技能数据", 技能Id, "大招", 默认值)` | 读 EX 表（Rance10EX.ex） |
| `EX_RA2String("卡牌数据", 行号, "Id")` | 按行号读 EX 表 |
| `Math.Min(a, b)`、`Math.Max`、`Math.Clamp(x, lo, hi)` | 数学库 |
| `Ｔ友方卡牌生成("卡名")` 等全角 `Ｔ` / `Ｐ` 开头的函数 | 原作者和 MOD 的工具函数，搜函数名就能看源码 |
| `g_party`、`g_playerSkill` | 部队、技能等全局对象 |


## 编译器还不支持的少数写法

「检查」会直接报错，不会生成错误代码。剩下的是零散情况：

- `?.` / `??` 的个别组合（类型转换后紧接虚方法、把 `x?` 直接当对象传）。常见的 `x?.m ?? 默认值`、`x?.F() ?? 默认值`、`a?.F() ?? b?.F() ?? 默认值`、`list?.Empty() ?? true`、`E::Parse(x) ?? 默认值`、`ref T r = a.At(i) ?? d;` 都可以用；
- 给引用变量赋 NULL（`p <- NULL;`）；
- 未指定类型的委托 `Set`；
- 个别库函数重载。

完整说明见根目录 `README.md`。
