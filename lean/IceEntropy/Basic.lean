/-
冰的残余熵：形式化地基（定义层）

本文件只固定**定义**，不证明任何实质定理。目标是把"冰规则 / 构型数 /
构型常数"这套语言在 Lean 4 + Mathlib 里说清楚，为日后形式化
`w(Ih) ≥ w(Ic)`（Onsager–Dupuis）或 `w(Ih) = w(Ic)`（开放）做准备。

物理对应：
* 顶点 = 氧原子；键 = 相邻氧之间的氢键；
* 每条键上的质子靠近某一端 ⟺ 给该键定向；
* Bernal–Fowler 冰规则 ⟺ 每个顶点入度 = 出度 = 2；
* 构型数 Z_N = 满足冰规则的定向数（= 该图的 Euler 定向数）；
* 构型常数 w = lim_N Z_N^{1/N}，残余熵 S = k_B ln w（每分子）。
-/
import Mathlib

namespace IceEntropy

open Filter Finset Topology

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

/-- 一个冰网络（氧骨架）：有限顶点类型 `V`、有限键类型 `B`，
`ends b` 给出键 `b` 的两个端点，`no_loop` 排除自环。

六方冰（wurtzite）与立方冰（金刚石结构）都取此形式，
区别只在 `ends` 所编码的图同构类。 -/
structure Network (V B : Type*) where
  ends : B → V × V
  no_loop : ∀ b, (ends b).1 ≠ (ends b).2

namespace Network

variable (N : Network V B)

/-- 定向 `o : B → Bool`：`true` 表示键指向 `ends b` 的第一端，`false` 指向第二端。 -/
def head (o : B → Bool) (b : B) : V :=
  if o b then (N.ends b).1 else (N.ends b).2

/-- 顶点 `v` 的入度：头端落在 `v` 的键的个数。 -/
def inDeg (o : B → Bool) (v : V) : ℕ :=
  (univ.filter (fun b => N.head o b = v)).card

/-- 冰规则：每个氧原子恰好有两条"近"质子（入度 = 2）。 -/
def IceRule (o : B → Bool) : Prop :=
  ∀ v : V, N.inDeg o v = 2

/-- 构型数 `Z_N`：满足冰规则的定向总数。 -/
noncomputable def count : ℕ := by
  classical
  exact (univ.filter (fun o : B → Bool => N.IceRule o)).card

/-- 每个分子的残余熵，单位 `k_B`。 -/
noncomputable def entropyPerMolecule (w : ℝ) : ℝ := Real.log w

end Network

/-- `w` 是序列 `Z` 的构型常数：`Z n ^ (1/n) → w`。

实际模型中 `Z n` 是边长 `n` 的环面（或 `n` 层）上的构型数；
极限存在性本身在有界度图上有次可乘性可用，但对具体冰网络仍需说明。 -/
def IsConfigConstant (Z : ℕ → ℕ) (w : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Z n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 w)

/-- Pauling (1935) 的估计：`w = 3/2`。 -/
noncomputable def paulingW : ℝ := 3 / 2

/-- 文献中的数值（Nagle 1966 系列展开）：`w ≈ 1.50685`。 -/
noncomputable def nagleW : ℝ := 1.50685

/-- 开放问题：六方冰与立方冰的构型常数是否相等。 -/
def HexCubicEntropyEquality (wHex wCub : ℝ) : Prop := wHex = wCub

/-- 已证的不等式（Onsager–Dupuis 1960）：六方冰的构型常数不小于立方冰。 -/
def HexGeCubic (wHex wCub : ℝ) : Prop := wCub ≤ wHex

end IceEntropy
