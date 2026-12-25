/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs

/-!
# The definitions the GPAC closure and separation statements are made of

A formal power series over `ℚ` is represented by its coefficient sequence `Series := ℕ → ℚ`,
where `f n` is the coefficient of `x ^ n` in `∑_{n ≥ 0} f n · x ^ n`.

A **polynomial ODE system** (`PolySys`) is a finite list of equations `[(a_0, P_0), …, (a_{N-1}, P_{N-1})]`
representing the autonomous initial value problem
$$y_v(0) = a_v, \qquad y_v'(x) = P_v(y_0(x), \dots, y_{N-1}(x)) \qquad (0 \le v < N)$$
with rational initial values `a_v : ℚ` and polynomial right-hand sides `P_v : PolyExpr`
having rational coefficients. A formal power series `f` is **GPAC-generable** (`IsGPAC f`)
if it is a component `W v` of the formal power-series solution `W` of some well-formed
polynomial ODE system.

A system is **affine-linear** (`PolySys.IsLinear`) if every product in every right-hand side
has at least one state-free (constant) factor, i.e., `y' = A y + b` with constant rational
matrix `A` and vector `b`.
-/

@[expose] public section

namespace GPACClosure

/-! ## Formal power series over `ℚ` -/

/-- A formal power series over `ℚ`, given by its sequence of Taylor coefficients:
`f n` is the coefficient of `x ^ n` in `∑_{n ≥ 0} f n · x ^ n`. -/
abbrev Series := ℕ → ℚ

/-- The constant formal power series `q` (`q` at degree `0`, and `0` at all degrees `≥ 1`). -/
def Series.const (q : ℚ) : Series :=
  fun n ↦ if n = 0 then q else 0

/-- The coordinate formal power series `x` (`1` at degree `1`, and `0` elsewhere). -/
def Series.varX : Series :=
  fun n ↦ if n = 1 then 1 else 0

/-- Pointwise addition `(f + g)_n = f_n + g_n` of formal power series. -/
def Series.add (f g : Series) : Series :=
  fun n ↦ f n + g n

/-- Pointwise subtraction `(f - g)_n = f_n - g_n` of formal power series. -/
def Series.sub (f g : Series) : Series :=
  fun n ↦ f n - g n

/-- Cauchy product `(f · g)_n = ∑_{j = 0}^{n} f_j · g_{n - j}` of formal power series. -/
def Series.mul (f g : Series) : Series :=
  fun n ↦ ∑ j ∈ Finset.range (n + 1), f j * g (n - j)

/-- Formal derivative `(f')_n = (n + 1) · f_{n + 1}` of a formal power series. -/
def Series.deriv (f : Series) : Series :=
  fun n ↦ ((n + 1 : ℕ) : ℚ) * f (n + 1)

/-- Formal antiderivative `(∫ f)_0 = 0`, `(∫ f)_{n + 1} = f_n / (n + 1)` with zero constant term. -/
def Series.integ (f : Series) : Series
  | 0 => 0
  | n + 1 => f n / ((n + 1 : ℕ) : ℚ)

/-- Zero-constant part `g(x) - g(0)` of a formal power series: `0` at degree `0` and
`g (n + 1)` at degree `n + 1`. -/
def Series.shiftZero (g : Series) : Series
  | 0 => 0
  | n + 1 => g (n + 1)

/-- Formal power `g ^ k` under the Cauchy product (`g ^ 0 = 1`, `g ^ (k + 1) = g ^ k · g`). -/
def Series.pow (g : Series) : ℕ → Series
  | 0 => Series.const 1
  | k + 1 => Series.mul (Series.pow g k) g

/-- Formal composition `f(g(x) - g(0))`: at degree `n`, the sum
`∑_{r = 0}^{n} f_r · ((g - g(0)) ^ r)_n`. Because `(g - g(0))^r` has zero coefficients
below degree `r`, truncating at `r ≤ n` is exact; when `g 0 = 0`, this is `f ∘ g`. -/
def Series.compZero (f g : Series) : Series :=
  fun n ↦ ∑ r ∈ Finset.range (n + 1), f r * Series.pow (Series.shiftZero g) r n

/-- The exponential formal power series `exp(x) = ∑_{n ≥ 0} x^n / n!`. -/
def Series.exp : Series :=
  fun n ↦ 1 / (Nat.factorial n : ℚ)

/-- The sine formal power series `sin(x) = ∑_{k ≥ 0} (-1)^k x^{2k+1} / (2k+1)!`. -/
def Series.sin : Series :=
  fun n ↦ if n % 2 = 1 then ((-1 : ℚ) ^ (n / 2)) / (Nat.factorial n : ℚ) else 0

/-- The cosine formal power series `cos(x) = ∑_{k ≥ 0} (-1)^k x^{2k} / (2k)!`. -/
def Series.cos : Series :=
  fun n ↦ if n % 2 = 0 then ((-1 : ℚ) ^ (n / 2)) / (Nat.factorial n : ℚ) else 0

/-- The geometric formal power series `1 / (1 - x) = ∑_{n ≥ 0} x^n`. -/
def Series.geom : Series :=
  fun _ ↦ 1

/-! ## Autonomous polynomial ODE systems (GPAC) -/

/-- Multivariate polynomial expression with rational constants in state variables `var 0, var 1, …`. -/
inductive PolyExpr : Type where
  /-- State variable `y_i`. -/
  | var : ℕ → PolyExpr
  /-- Rational constant `q`. -/
  | const : ℚ → PolyExpr
  /-- Sum of two polynomial expressions. -/
  | add : PolyExpr → PolyExpr → PolyExpr
  /-- Difference of two polynomial expressions. -/
  | sub : PolyExpr → PolyExpr → PolyExpr
  /-- Product of two polynomial expressions. -/
  | mul : PolyExpr → PolyExpr → PolyExpr

/-- Well-formedness in `n` variables: every state variable index occurring in `e` is `< n`. -/
def PolyExpr.WF (n : ℕ) : PolyExpr → Prop
  | .var i => i < n
  | .const _ => True
  | .add a b => a.WF n ∧ b.WF n
  | .sub a b => a.WF n ∧ b.WF n
  | .mul a b => a.WF n ∧ b.WF n

/-- Shift all state variable indices in `e` upward by `offset`. -/
def PolyExpr.shiftVars (offset : ℕ) : PolyExpr → PolyExpr
  | .var i => .var (i + offset)
  | .const q => .const q
  | .add a b => .add (a.shiftVars offset) (b.shiftVars offset)
  | .sub a b => .sub (a.shiftVars offset) (b.shiftVars offset)
  | .mul a b => .mul (a.shiftVars offset) (b.shiftVars offset)

/-- Evaluate a polynomial expression `e` on a state vector `W : ℕ → Series` of formal power series. -/
def PolyExpr.eval (W : ℕ → Series) : PolyExpr → Series
  | .var i => W i
  | .const q => Series.const q
  | .add a b => Series.add (a.eval W) (b.eval W)
  | .sub a b => Series.sub (a.eval W) (b.eval W)
  | .mul a b => Series.mul (a.eval W) (b.eval W)

/-- A finite autonomous polynomial initial value problem `[(a_0, P_0), …, (a_{N-1}, P_{N-1})]`,
representing `y_v(0) = a_v`, `y_v' = P_v(y_0, …, y_{N-1})` for `0 ≤ v < N`. -/
abbrev PolySys := List (ℚ × PolyExpr)

/-- Well-formedness of a polynomial ODE system: every right-hand side `P_v` references only
variables `< sys.length`. -/
def PolySys.WF (sys : PolySys) : Prop :=
  ∀ p ∈ sys, p.2.WF sys.length

/-- `W : ℕ → Series` is a formal power-series solution of the polynomial IVP `sys`:
for every component `v < sys.length`, `W v 0 = sys[v].1` and `Series.deriv (W v) = sys[v].2.eval W`. -/
def PolySys.Solves (sys : PolySys) (W : ℕ → Series) : Prop :=
  ∀ (v : ℕ) (hv : v < sys.length),
    W v 0 = sys[v].1 ∧ ∀ n, Series.deriv (W v) n = sys[v].2.eval W n

/-- **The GPAC (polynomial-ODE generable) class**: `f : Series` belongs to `IsGPAC` iff
`f` is a component `W v` of the formal power-series solution of some well-formed finite
autonomous polynomial ODE system with rational initial data. -/
def IsGPAC (f : Series) : Prop :=
  ∃ (sys : PolySys) (W : ℕ → Series) (v : ℕ),
    sys.WF ∧ sys.Solves W ∧ v < sys.length ∧ W v = f

/-! ## Implicit-equation evaluation and partial differentiation -/

/-- Evaluation of a coupled polynomial relation `E(X_0, …, X_{nX-1}, Z_0 ∘ y, …, Z_{nY-1} ∘ y)`
where variables `u < nX` read `X u` and variables `u ≥ nX` read `Series.compZero (Z (u - nX)) y`. -/
def impEval (nX : ℕ) (X Z : ℕ → Series) (E : PolyExpr) (y : Series) : Series :=
  E.eval (fun u ↦ if u < nX then X u else Series.compZero (Z (u - nX)) y)

/-- Symbolic partial derivative `∂_y E` of `E(X, Z(y))` along the `y`-system `sysY`:
variables `< nX` (belonging to `X(x)`) differentiate to `0`, and each variable `u ≥ nX`
(representing `Z_{u - nX}(y)`) differentiates to `(sysY[u - nX].2)` shifted by `nX`. -/
def impEy (nX : ℕ) (sysY : PolySys) : PolyExpr → PolyExpr
  | .var u =>
      if u < nX then .const 0
      else (sysY.getD (u - nX) (0, .const 0)).2.shiftVars nX
  | .const _ => .const 0
  | .add a b => .add (impEy nX sysY a) (impEy nX sysY b)
  | .sub a b => .sub (impEy nX sysY a) (impEy nX sysY b)
  | .mul a b => .add (.mul (impEy nX sysY a) b) (.mul a (impEy nX sysY b))

/-! ## Affine-linear polynomial ODE systems -/

/-- `e` contains no state variables (a purely constant rational expression). -/
def PolyExpr.NoVars : PolyExpr → Prop
  | .var _ => False
  | .const _ => True
  | .add a b => a.NoVars ∧ b.NoVars
  | .sub a b => a.NoVars ∧ b.NoVars
  | .mul a b => a.NoVars ∧ b.NoVars

/-- `e` is affine-linear in the state variables: every product multiplies at least one
state-free constant factor (`NoVars`) by an affine-linear factor. -/
def PolyExpr.IsLinear : PolyExpr → Prop
  | .var _ => True
  | .const _ => True
  | .add a b => a.IsLinear ∧ b.IsLinear
  | .sub a b => a.IsLinear ∧ b.IsLinear
  | .mul a b => (a.NoVars ∧ b.IsLinear) ∨ (b.NoVars ∧ a.IsLinear)

/-- A well-formed polynomial ODE system whose right-hand sides are all affine-linear
in the state variables (i.e., constant-coefficient linear ODE systems `y' = A y + b`). -/
def PolySys.IsLinear (sys : PolySys) : Prop :=
  sys.WF ∧ ∀ p ∈ sys, p.2.IsLinear

end GPACClosure
