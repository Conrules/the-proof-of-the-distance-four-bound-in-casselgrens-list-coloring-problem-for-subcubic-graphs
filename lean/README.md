# Casselgren 三度图禁色问题的 Lean 形式化

`Casselgren.distance_four` 对应修订稿定理 1.1。图为有限简单图，最大度至多三且无 \(K_4\)。任意两个不同标记顶点在图中相距至少四。标记顶点的名单至少含两色，其余顶点的名单至少含三色。名单可以取自任意一个有可判定相等关系的颜色类型。 [Casselgren 原题](https://arxiv.org/html/2303.06917#S2)

修订稿经菱形两态归约后使用度对应染色。Lean 核验了这一步使用的有限简单图情形。 [Bernshteyn–Kostochka–Pron](https://arxiv.org/html/1609.00763#S3)

## 已完整核验

| 定理 | 位置 |
|---|---|
| 修订稿定理 1.1，允许任意双色、三色或更多颜色的名单 | [`Casselgren.distance_four`](Casselgren/Main.lean) |
| 统一三色板上每个标记点禁止指定一色 | [`Casselgren.distance_four_common_palette`](Casselgren/Main.lean) |
| 原论文的距离三紧例 | [`Casselgren.Tightness.distance_three_counterexample`](Casselgren/Tightness.lean) |

证明先核验菱形两态、共外邻消除及整图收缩，再对所得 DP 染色判定应用有限简单图的度对应染色引理。连通坏分量的叶圈经距离约束化为普通四圈。四圈的任意二名单可以着色，完成反证。恢复端点色与内部染色后得到原图的名单染色。

`Audit.lean` 输出定理及传递公理。完整构建和审计已通过 Lean 4.33.1，公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。


## 构建与审计

在本目录使用 Lean 4.33.1 和锁定的 Mathlib 依赖。

~~~sh
lake exe cache get
lake build Casselgren
lake env lean Casselgren/Audit.lean
~~~
