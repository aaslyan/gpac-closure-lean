/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import GPACClosure.SeriesAlgebra
import Mathlib.Tactic

/-!
# Existence and uniqueness of polynomial ODE solutions, symbolic differentiation, and standard members

Every well-formed autonomous polynomial ODE system `sys : PolySys` has a unique formal
power-series solution (`sol_exists_unique`), constructed recursively by `PolySys.sol`.
We also establish symbolic differentiation along a system (`PolyExpr.eval_deriv`) and show
that constants, `x`, `exp`, `sin`, `cos`, and `1 / (1 - x)` belong to `IsGPAC`.
-/

@[expose] public section

namespace GPACClosure

/-! ## Canonical solution of a polynomial ODE system -/

/-- Build the state vector up to degree `n` by structural recursion on `n`:
at degree `0` every variable takes its initial value `sys[v].1`, and at degree `n + 1`
every variable takes `sys[v].2.eval W n / (n + 1)`. -/
def PolySys.solUpTo (sys : PolySys) : ℕ → (ℕ → Series)
  | 0 => fun v m ↦ if m = 0 then (sys.getD v (0, .const 0)).1 else 0
  | n + 1 =>
    let W := PolySys.solUpTo sys n
    fun v m ↦
      if m ≤ n then W v m
      else if m = n + 1 then (sys.getD v (0, .const 0)).2.eval W n / ((n + 1 : ℕ) : ℚ)
      else 0

/-- The canonical formal power-series solution of `sys`: coefficient `n` of component `v`. -/
def PolySys.sol (sys : PolySys) (v n : ℕ) : ℚ :=
  PolySys.solUpTo sys n v n

theorem PolySys.solUpTo_stable (sys : PolySys) :
    ∀ {n m : ℕ}, m ≤ n → ∀ v, PolySys.solUpTo sys n v m = PolySys.solUpTo sys m v m
  | 0, 0, _, _ => rfl
  | 0, m + 1, h, _ => absurd h (Nat.not_succ_le_zero m)
  | n + 1, m, h, v => by
    by_cases hmn : m ≤ n
    · simp only [PolySys.solUpTo, hmn, ↓reduceIte]
      exact PolySys.solUpTo_stable sys hmn v
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      rfl

theorem PolySys.solUpTo_eq_sol (sys : PolySys) {n m : ℕ} (h : m ≤ n) (v : ℕ) :
    PolySys.solUpTo sys n v m = PolySys.sol sys v m :=
  PolySys.solUpTo_stable sys h v

theorem PolySys.getD_eq_getElem (sys : PolySys) {v : ℕ} (hv : v < sys.length) :
    sys.getD v (0, .const 0) = sys[v] := by
  simp [List.getD, hv]

theorem PolySys.sol_zero (sys : PolySys) {v : ℕ} (hv : v < sys.length) :
    PolySys.sol sys v 0 = sys[v].1 := by
  simp [PolySys.sol, PolySys.solUpTo, hv]

theorem PolySys.sol_succ (sys : PolySys) (hwf : sys.WF) {v : ℕ} (hv : v < sys.length) (n : ℕ) :
    PolySys.sol sys v (n + 1) = sys[v].2.eval (PolySys.sol sys) n / ((n + 1 : ℕ) : ℚ) := by
  have h1 : PolySys.sol sys v (n + 1) =
      (sys.getD v (0, .const 0)).2.eval (PolySys.solUpTo sys n) n / ((n + 1 : ℕ) : ℚ) := by
    simp [PolySys.sol, PolySys.solUpTo]
  rw [h1, PolySys.getD_eq_getElem sys hv]
  have hPv : sys[v].2.WF sys.length := hwf sys[v] (List.getElem_mem hv)
  have hev : sys[v].2.eval (PolySys.solUpTo sys n) n = sys[v].2.eval (PolySys.sol sys) n :=
    PolyExpr.eval_congr_le
      (fun u _ m hm ↦ PolySys.solUpTo_eq_sol sys hm u) sys[v].2 hPv n le_rfl
  rw [hev]

/-- The canonical construction `PolySys.sol sys` solves every well-formed system `sys`. -/
theorem PolySys.sol_solves (sys : PolySys) (hwf : sys.WF) :
    sys.Solves (PolySys.sol sys) := by
  intro v hv
  refine ⟨PolySys.sol_zero sys hv, fun n ↦ ?_⟩
  rw [Series.deriv_apply, PolySys.sol_succ sys hwf hv n]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-- Any two solutions of a well-formed polynomial ODE system agree on all components `< sys.length`. -/
theorem PolySys.sol_unique (sys : PolySys) (hwf : sys.WF) {W₁ W₂ : ℕ → Series}
    (h₁ : sys.Solves W₁) (h₂ : sys.Solves W₂) :
    ∀ v < sys.length, W₁ v = W₂ v := by
  have hdeg : ∀ n : ℕ, ∀ v < sys.length, W₁ v n = W₂ v n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      intro v hv
      cases m with
      | zero =>
        rw [(h₁ v hv).1, (h₂ v hv).1]
      | succ k =>
        have hd₁ := (h₁ v hv).2 k
        have hd₂ := (h₂ v hv).2 k
        have hPv : sys[v].2.WF sys.length := hwf sys[v] (List.getElem_mem hv)
        have hev : sys[v].2.eval W₁ k = sys[v].2.eval W₂ k :=
          PolyExpr.eval_congr_le
            (fun u hu j hj ↦ ih j (Nat.lt_succ_of_le hj) u hu) sys[v].2 hPv k le_rfl
        have hmul : ((k + 1 : ℕ) : ℚ) * W₁ v (k + 1) = ((k + 1 : ℕ) : ℚ) * W₂ v (k + 1) := by
          calc ((k + 1 : ℕ) : ℚ) * W₁ v (k + 1)
              = Series.deriv (W₁ v) k := rfl
            _ = sys[v].2.eval W₁ k := hd₁
            _ = sys[v].2.eval W₂ k := hev
            _ = Series.deriv (W₂ v) k := hd₂.symm
            _ = ((k + 1 : ℕ) : ℚ) * W₂ v (k + 1) := rfl
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne hmul
  intro v hv
  exact funext fun n ↦ hdeg n v hv

/-- **Existence and uniqueness of formal power-series solutions**:
every well-formed autonomous polynomial IVP `sys` has a formal power-series solution `W`,
and any two solutions agree on every component `v < sys.length`. -/
theorem sol_exists_unique (sys : PolySys) (hwf : sys.WF) :
    (∃ W : ℕ → Series, sys.Solves W) ∧
    (∀ W₁ W₂ : ℕ → Series, sys.Solves W₁ → sys.Solves W₂ →
      ∀ v < sys.length, W₁ v = W₂ v) :=
  ⟨⟨PolySys.sol sys, PolySys.sol_solves sys hwf⟩,
   fun _ _ h₁ h₂ ↦ PolySys.sol_unique sys hwf h₁ h₂⟩

/-- Helper for linear-homogeneous uniqueness: if `r 0 = 0` and `r' = A · r`, then `r = 0`. -/
theorem Series.eq_zero_of_deriv_mul {A r : Series}
    (h0 : r 0 = 0) (hd : ∀ n, Series.deriv r n = Series.mul A r n) :
    r = Series.const 0 := by
  have hall : ∀ n, r n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero => exact h0
      | succ k =>
        have hdk := hd k
        rw [Series.deriv_apply, Series.mul_apply] at hdk
        have hsum : ∑ j ∈ Finset.range (k + 1), A j * r (k - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [ih (k - j) (by omega)]; ring
        rw [hsum] at hdk
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hdk).resolve_left hne
  funext n
  rw [hall n]
  cases n <;> rfl

/-! ## Symbolic differentiation along a polynomial ODE system -/

/-- Symbolic derivative of `e : PolyExpr` along the ODE system `sys`, replacing each
state variable `var i` by its right-hand side `sys[i].2` and applying the Leibniz rule. -/
def PolyExpr.derivSym (sys : PolySys) : PolyExpr → PolyExpr
  | .var i => (sys.getD i (0, .const 0)).2
  | .const _ => .const 0
  | .add a b => .add (a.derivSym sys) (b.derivSym sys)
  | .sub a b => .sub (a.derivSym sys) (b.derivSym sys)
  | .mul a b => .add (.mul (a.derivSym sys) b) (.mul a (b.derivSym sys))

theorem PolyExpr.derivSym_wf (sys : PolySys) (hwf : sys.WF) :
    ∀ {e : PolyExpr}, e.WF sys.length → (e.derivSym sys).WF sys.length
  | .var i, hi => by
    simp only [PolyExpr.derivSym, PolySys.getD_eq_getElem sys hi]
    exact hwf sys[i] (List.getElem_mem hi)
  | .const _, _ => trivial
  | .add _ _, h => ⟨PolyExpr.derivSym_wf sys hwf h.1, PolyExpr.derivSym_wf sys hwf h.2⟩
  | .sub _ _, h => ⟨PolyExpr.derivSym_wf sys hwf h.1, PolyExpr.derivSym_wf sys hwf h.2⟩
  | .mul _ _, h =>
    ⟨⟨PolyExpr.derivSym_wf sys hwf h.1, h.2⟩, ⟨h.1, PolyExpr.derivSym_wf sys hwf h.2⟩⟩

/-- Differentiating `e.eval W` along a solution `W` of `sys` equals `(e.derivSym sys).eval W`. -/
theorem PolyExpr.eval_deriv (sys : PolySys) {W : ℕ → Series} (hW : sys.Solves W) :
    ∀ {e : PolyExpr}, e.WF sys.length → ∀ n,
      Series.deriv (e.eval W) n = (e.derivSym sys).eval W n
  | .var i, hi, n => by
    simp only [PolyExpr.eval, PolyExpr.derivSym, PolySys.getD_eq_getElem sys hi]
    exact (hW i hi).2 n
  | .const q, _, n => by
    simp only [PolyExpr.eval, PolyExpr.derivSym]
    rw [Series.deriv_const]
    cases n <;> rfl
  | .add a b, h, n => by
    simp only [PolyExpr.eval, PolyExpr.derivSym, Series.add]
    rw [Series.deriv_add, PolyExpr.eval_deriv sys hW h.1 n, PolyExpr.eval_deriv sys hW h.2 n]
  | .sub a b, h, n => by
    simp only [PolyExpr.eval, PolyExpr.derivSym, Series.sub]
    rw [Series.deriv_sub, PolyExpr.eval_deriv sys hW h.1 n, PolyExpr.eval_deriv sys hW h.2 n]
  | .mul a b, h, n => by
    simp only [PolyExpr.eval, PolyExpr.derivSym, Series.add]
    rw [Series.deriv_mul]
    have h1 : Series.mul (Series.deriv (a.eval W)) (b.eval W) n =
        Series.mul ((a.derivSym sys).eval W) (b.eval W) n :=
      Series.mul_congr_le (fun j _ ↦ PolyExpr.eval_deriv sys hW h.1 j) (fun _ _ ↦ rfl)
    have h2 : Series.mul (a.eval W) (Series.deriv (b.eval W)) n =
        Series.mul (a.eval W) ((b.derivSym sys).eval W) n :=
      Series.mul_congr_le (fun _ _ ↦ rfl) (fun j _ ↦ PolyExpr.eval_deriv sys hW h.2 j)
    rw [h1, h2]

/-! ## Standard analytic series in `IsGPAC` -/

/-- Every constant formal power series `q` is GPAC-generable (`y' = 0, y(0) = q`). -/
theorem isGPAC_const (q : ℚ) : IsGPAC (Series.const q) := by
  refine ⟨[(q, .const 0)], fun _ ↦ Series.const q, 0, ?_, ?_, by simp, rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    trivial
  · intro v hv
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    refine ⟨rfl, fun n ↦ ?_⟩
    simp only [List.getElem_cons_zero, PolyExpr.eval]
    rw [Series.deriv_const]
    cases n <;> rfl

/-- The coordinate function `x` is GPAC-generable (`y' = 1, y(0) = 0`). -/
theorem isGPAC_varX : IsGPAC Series.varX := by
  refine ⟨[(0, .const 1)], fun _ ↦ Series.varX, 0, ?_, ?_, by simp, rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    trivial
  · intro v hv
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    refine ⟨rfl, fun n ↦ ?_⟩
    simp only [List.getElem_cons_zero, PolyExpr.eval]
    exact Series.deriv_varX n

/-- The exponential series `exp(x)` is GPAC-generable (`y' = y, y(0) = 1`). -/
theorem isGPAC_exp : IsGPAC Series.exp := by
  refine ⟨[(1, .var 0)], fun _ ↦ Series.exp, 0, ?_, ?_, by simp, rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [PolyExpr.WF]
  · intro v hv
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    refine ⟨by simp [Series.exp], fun n ↦ ?_⟩
    simp only [List.getElem_cons_zero, PolyExpr.eval, Series.deriv, Series.exp]
    rw [Nat.factorial_succ]
    push_cast
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    field_simp

private def sinCosSys : PolySys :=
  [(0, .var 1), (1, .sub (.const 0) (.var 0))]

private def sinCosState : ℕ → Series
  | 0 => Series.sin
  | _ => Series.cos

private theorem sinCos_deriv_sin (n : ℕ) : Series.deriv Series.sin n = Series.cos n := by
  simp only [Series.deriv, Series.sin, Series.cos]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    simp only [h1, h, ↓reduceIte, hdiv, Nat.factorial_succ]
    push_cast
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    field_simp
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    simp only [h1, h, ↓reduceIte, mul_zero]

private theorem sinCos_deriv_cos (n : ℕ) : Series.deriv Series.cos n = 0 - Series.sin n := by
  simp only [Series.deriv, Series.sin, Series.cos]
  by_cases h : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h1, h, ↓reduceIte, hdiv, pow_succ, Nat.factorial_succ]
    push_cast
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [h1, h, ↓reduceIte]
    ring

private theorem sinCosSys_wf : sinCosSys.WF := by
  intro p hp
  simp only [sinCosSys, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp [PolyExpr.WF, sinCosSys]
  · simp [PolyExpr.WF, sinCosSys]

private theorem sinCosSys_solves : sinCosSys.Solves sinCosState := by
  intro v hv
  simp only [sinCosSys, List.length_cons, List.length_nil] at hv
  interval_cases v
  · refine ⟨by simp [sinCosState, Series.sin, sinCosSys], fun n ↦ ?_⟩
    exact sinCos_deriv_sin n
  · refine ⟨by simp [sinCosState, Series.cos, sinCosSys], fun n ↦ ?_⟩
    simp only [sinCosSys, List.getElem_cons_succ, List.getElem_cons_zero,
      PolyExpr.eval, Series.sub, sinCosState]
    rw [sinCos_deriv_cos n]
    cases n <;> simp [Series.const]

/-- The sine series `sin(x)` is GPAC-generable (`u' = v, v' = -u`). -/
theorem isGPAC_sin : IsGPAC Series.sin :=
  ⟨sinCosSys, sinCosState, 0, sinCosSys_wf, sinCosSys_solves, by simp [sinCosSys], rfl⟩

/-- The cosine series `cos(x)` is GPAC-generable (`u' = v, v' = -u`). -/
theorem isGPAC_cos : IsGPAC Series.cos :=
  ⟨sinCosSys, sinCosState, 1, sinCosSys_wf, sinCosSys_solves, by simp [sinCosSys], rfl⟩

/-- The geometric series `1 / (1 - x) = ∑ x^n` is GPAC-generable (`y' = y^2, y(0) = 1`). -/
theorem isGPAC_geom : IsGPAC Series.geom := by
  refine ⟨[(1, .mul (.var 0) (.var 0))], fun _ ↦ Series.geom, 0, ?_, ?_, by simp, rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [PolyExpr.WF]
  · intro v hv
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    refine ⟨rfl, fun n ↦ ?_⟩
    simp [PolyExpr.eval, Series.deriv, Series.mul, Series.geom]

end GPACClosure
