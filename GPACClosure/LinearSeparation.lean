/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import GPACClosure.PolyODE
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Exponential-type growth for linear GPAC systems and separation from nonlinear GPAC

Every component of every affine-linear polynomial ODE system (`PolySys.IsLinear`) of arbitrary
dimension satisfies an exponential-type factorial decay bound
$$|W_v(n)| \cdot n! \le 2^M \cdot (2^R)^n \qquad (\text{`linear_factorial_bound`}).$$
In contrast, the geometric series `Series.geom` (`1 / (1 - x) = ∑ x^n`) belongs to `IsGPAC`
(`isGPAC_geom`, via the 1-variable quadratic ODE `y' = y^2`), yet violates every factorial
bound — hence **no linear GPAC system of any dimension can generate `Series.geom`**
(`geom_not_linear_gpac`).
-/

@[expose] public section

namespace GPACClosure

/-! ## Scalar majorant bound for linear polynomial expressions -/

/-- Simple rational majorant bound `Φ_e(K)` for a polynomial expression `e : PolyExpr`
evaluated on state variables bounded by `K ≥ 0`. -/
def PolyExpr.bound (K : ℚ) : PolyExpr → ℚ
  | .var _ => K
  | .const q => |q|
  | .add a b => a.bound K + b.bound K
  | .sub a b => a.bound K + b.bound K
  | .mul a b => a.bound K * b.bound K

theorem PolyExpr.bound_nonneg (e : PolyExpr) {K : ℚ} (hK : 0 ≤ K) : 0 ≤ e.bound K := by
  induction e with
  | var _ => exact hK
  | const _ => exact abs_nonneg _
  | add _ _ iha ihb => exact add_nonneg iha ihb
  | sub _ _ iha ihb => exact add_nonneg iha ihb
  | mul _ _ iha ihb => exact mul_nonneg iha ihb

/-- Every state-free expression (`NoVars`) vanishes at all degrees `k + 1 ≥ 1`. -/
theorem PolyExpr.eval_noVars_succ_zero :
    ∀ {e : PolyExpr}, e.NoVars → ∀ (W : ℕ → Series) (k : ℕ), e.eval W (k + 1) = 0
  | .var _, h, _, _ => nomatch h
  | .const _, _, _, _ => rfl
  | .add a b, h, W, k => by
    simp only [PolyExpr.eval, Series.add]
    rw [PolyExpr.eval_noVars_succ_zero h.1 W k, PolyExpr.eval_noVars_succ_zero h.2 W k, add_zero]
  | .sub a b, h, W, k => by
    simp only [PolyExpr.eval, Series.sub]
    rw [PolyExpr.eval_noVars_succ_zero h.1 W k, PolyExpr.eval_noVars_succ_zero h.2 W k, sub_zero]
  | .mul a b, h, W, k => by
    simp only [PolyExpr.eval, Series.mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases j with
    | zero =>
      rw [Nat.sub_zero, PolyExpr.eval_noVars_succ_zero h.2 W k, mul_zero]
    | succ m =>
      rw [PolyExpr.eval_noVars_succ_zero h.1 W m, zero_mul]

/-- At degree `0`, any state-free expression `e` satisfies `|e.eval W 0| ≤ e.bound K`. -/
theorem PolyExpr.eval_noVars_zero_bound :
    ∀ {e : PolyExpr}, e.NoVars → ∀ (W : ℕ → Series) {K : ℚ}, 0 ≤ K →
      |e.eval W 0| ≤ e.bound K
  | .var _, h, _, _, _ => nomatch h
  | .const _, _, _, _, _ => le_refl _
  | .add a b, h, W, K, hK => by
    simp only [PolyExpr.eval, Series.add, PolyExpr.bound]
    have ha := PolyExpr.eval_noVars_zero_bound h.1 W hK
    have hb := PolyExpr.eval_noVars_zero_bound h.2 W hK
    have htri := abs_add_le (a.eval W 0) (b.eval W 0)
    linarith
  | .sub a b, h, W, K, hK => by
    simp only [PolyExpr.eval, Series.sub, PolyExpr.bound]
    have ha := PolyExpr.eval_noVars_zero_bound h.1 W hK
    have hb := PolyExpr.eval_noVars_zero_bound h.2 W hK
    have htri := abs_sub (a.eval W 0) (b.eval W 0)
    linarith
  | .mul a b, h, W, K, hK => by
    change |∑ j ∈ Finset.range 1, a.eval W j * b.eval W (0 - j)| ≤ a.bound K * b.bound K
    rw [Finset.sum_range_one, Nat.sub_zero, abs_mul]
    have ha := PolyExpr.eval_noVars_zero_bound h.1 W hK
    have hb := PolyExpr.eval_noVars_zero_bound h.2 W hK
    exact mul_le_mul ha hb (abs_nonneg _) (a.bound_nonneg hK)

private theorem mul_noVars_left (a b : PolyExpr) (ha : a.NoVars) (W : ℕ → Series) (m : ℕ) :
    (PolyExpr.mul a b).eval W m = a.eval W 0 * b.eval W m := by
  simp only [PolyExpr.eval, Series.mul, Finset.sum_range_succ' _ m, Nat.sub_zero]
  have htail : ∑ k ∈ Finset.range m, a.eval W (k + 1) * b.eval W (m - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [PolyExpr.eval_noVars_succ_zero ha W k, zero_mul]
  rw [htail, zero_add]

private theorem mul_noVars_right (a b : PolyExpr) (hb : b.NoVars) (W : ℕ → Series) (m : ℕ) :
    (PolyExpr.mul a b).eval W m = a.eval W m * b.eval W 0 := by
  simp only [PolyExpr.eval, Series.mul, Finset.sum_range_succ _ m, Nat.sub_self]
  have hhead : ∑ j ∈ Finset.range m, a.eval W j * b.eval W (m - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : m - j = (m - 1 - j) + 1 := by omega
    rw [hsub, PolyExpr.eval_noVars_succ_zero hb W (m - 1 - j), mul_zero]
  rw [hhead, zero_add]

/-- Factorial bound preservation for affine-linear `PolyExpr` expressions. -/
theorem PolyExpr.eval_linear_fact_bound (e : PolyExpr) (N : ℕ)
    (hWF : e.WF N) (hLin : e.IsLinear) (W : ℕ → Series) {K B : ℚ}
    (hK : 0 ≤ K) (hB : 1 ≤ B) (n : ℕ)
    (hW : ∀ u < N, ∀ m ≤ n, |W u m| * (Nat.factorial m : ℚ) ≤ K * B ^ m) :
    ∀ m ≤ n, |e.eval W m| * (Nat.factorial m : ℚ) ≤ e.bound K * B ^ m := by
  have hB0 : (0 : ℚ) ≤ B := by linarith
  induction e with
  | var i =>
    intro m hm
    exact hW i hWF m hm
  | const q =>
    intro m _
    simp only [PolyExpr.eval, PolyExpr.bound]
    cases m with
    | zero =>
      simp [Series.const]
    | succ k =>
      simp only [Series.const, Nat.succ_ne_zero, ↓reduceIte, abs_zero, zero_mul]
      positivity
  | add a b iha ihb =>
    intro m hm
    simp only [PolyExpr.eval, Series.add, PolyExpr.bound]
    have ha := iha hWF.1 hLin.1 m hm
    have hb := ihb hWF.2 hLin.2 m hm
    have htri := mul_le_mul_of_nonneg_right
      (abs_add_le (a.eval W m) (b.eval W m))
      (show (0 : ℚ) ≤ (Nat.factorial m : ℚ) by positivity)
    have hring : (a.bound K + b.bound K) * B ^ m = a.bound K * B ^ m + b.bound K * B ^ m := by
      ring
    linarith
  | sub a b iha ihb =>
    intro m hm
    simp only [PolyExpr.eval, Series.sub, PolyExpr.bound]
    have ha := iha hWF.1 hLin.1 m hm
    have hb := ihb hWF.2 hLin.2 m hm
    have htri := mul_le_mul_of_nonneg_right
      (abs_sub (a.eval W m) (b.eval W m))
      (show (0 : ℚ) ≤ (Nat.factorial m : ℚ) by positivity)
    have hring : (a.bound K + b.bound K) * B ^ m = a.bound K * B ^ m + b.bound K * B ^ m := by
      ring
    linarith
  | mul a b iha ihb =>
    intro m hm
    simp only [PolyExpr.bound]
    rcases hLin with ⟨haNV, hbLin⟩ | ⟨hbNV, haLin⟩
    · rw [mul_noVars_left a b haNV W m, abs_mul, mul_assoc]
      have ha := PolyExpr.eval_noVars_zero_bound haNV W hK
      have hb := ihb hWF.2 hbLin m hm
      have hprod := mul_le_mul ha hb (by positivity) (a.bound_nonneg hK)
      linarith [show a.bound K * (b.bound K * B ^ m) = a.bound K * b.bound K * B ^ m by ring]
    · rw [mul_noVars_right a b hbNV W m, abs_mul,
          show |a.eval W m| * |b.eval W 0| * (Nat.factorial m : ℚ) =
            |b.eval W 0| * (|a.eval W m| * (Nat.factorial m : ℚ)) by ring]
      have hb := PolyExpr.eval_noVars_zero_bound hbNV W hK
      have ha := iha hWF.1 haLin m hm
      have hprod := mul_le_mul hb ha (by positivity) (b.bound_nonneg hK)
      linarith [show b.bound K * (a.bound K * B ^ m) = a.bound K * b.bound K * B ^ m by ring]

/-- Direct ODE-recurrence factorial majorant for any affine-linear GPAC system `sys`. -/
theorem sol_linear_fact_bound (sys : PolySys) (hlin : sys.IsLinear)
    {W : ℕ → Series} (hsol : sys.Solves W)
    {K B : ℚ} (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hInit : ∀ p ∈ sys, |p.1| ≤ K)
    (hStep : ∀ p ∈ sys, p.2.bound K ≤ K * B) :
    ∀ n : ℕ, ∀ v < sys.length, |W v n| * (Nat.factorial n : ℚ) ≤ K * B ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro v hv
    have hp_mem := List.getElem_mem hv
    have hPv : sys[v].2.WF sys.length := hlin.1 sys[v] hp_mem
    have hPlin : sys[v].2.IsLinear := hlin.2 sys[v] hp_mem
    cases m with
    | zero =>
      rw [(hsol v hv).1]
      simp [hInit sys[v] hp_mem]
    | succ k =>
      have hd := (hsol v hv).2 k
      rw [Series.deriv_apply] at hd
      have hk1_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have hW_eq : |W v (k + 1)| * (Nat.factorial (k + 1) : ℚ) =
          |sys[v].2.eval W k| * (Nat.factorial k : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        have h1 : |W v (k + 1)| * (((k : ℚ) + 1) * (Nat.factorial k : ℚ)) =
            |((k + 1 : ℕ) : ℚ) * W v (k + 1)| * (Nat.factorial k : ℚ) := by
          rw [abs_mul, abs_of_pos hk1_pos]
          push_cast
          ring
        rw [h1, hd]
      rw [hW_eq]
      have hexpr := PolyExpr.eval_linear_fact_bound sys[v].2 sys.length hPv hPlin W hK hB k
        (fun u hu j hj ↦ ih j (Nat.lt_succ_of_le hj) u hu) k le_rfl
      have hstep_v := hStep sys[v] hp_mem
      have hB0 : (0 : ℚ) ≤ B := by linarith
      have hscale : sys[v].2.bound K * B ^ k ≤ (K * B) * B ^ k :=
        mul_le_mul_of_nonneg_right hstep_v (by positivity)
      have hpow : (K * B) * B ^ k = K * B ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith

private theorem exists_pow2_ge (q : ℚ) : ∃ k : ℕ, q ≤ (2 : ℚ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_ge q
  refine ⟨n, le_trans hn ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem list_exists_upper_bound {α : Type} (l : List α) (f : α → ℚ) :
    ∃ C : ℚ, 1 ≤ C ∧ ∀ x ∈ l, f x ≤ C := by
  induction l with
  | nil => exact ⟨1, le_rfl, fun _ h ↦ nomatch h⟩
  | cons a t ih =>
    rcases ih with ⟨C, hC1, hCt⟩
    refine ⟨max C (f a), le_trans hC1 (le_max_left _ _), fun x hx ↦ ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_right _ _
    · exact le_trans (hCt x hx) (le_max_left _ _)

/-- **Exponential-type factorial bound for every affine-linear GPAC system**:
for every affine-linear polynomial ODE system `sys` of any dimension and any solution `W`,
there exist `M, R : ℕ` such that `|W v n| · n! ≤ 2^M · (2^R)^n` for every component
`v < sys.length` and every degree `n`. -/
theorem linear_factorial_bound (sys : PolySys) (hlin : sys.IsLinear)
    {W : ℕ → Series} (hsol : sys.Solves W) :
    ∃ M R : ℕ, ∀ v < sys.length, ∀ n : ℕ,
      |W v n| * (Nat.factorial n : ℚ) ≤ (2 : ℚ) ^ M * ((2 : ℚ) ^ R) ^ n := by
  obtain ⟨K₀, hK₀1, hInit₀⟩ := list_exists_upper_bound sys (fun p ↦ |p.1|)
  obtain ⟨M, hM⟩ := exists_pow2_ge K₀
  let K : ℚ := (2 : ℚ) ^ M
  have hK1 : (1 : ℚ) ≤ K := one_le_pow₀ (by norm_num)
  have hInit : ∀ p ∈ sys, |p.1| ≤ K := fun p hp ↦ le_trans (hInit₀ p hp) hM
  obtain ⟨B₀, hB₀1, hStep₀⟩ := list_exists_upper_bound sys (fun p ↦ p.2.bound K)
  obtain ⟨R, hR⟩ := exists_pow2_ge B₀
  let B : ℚ := (2 : ℚ) ^ R
  have hB1 : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hStep : ∀ p ∈ sys, p.2.bound K ≤ K * B := fun p hp ↦ by
    have h1 : p.2.bound K ≤ B := le_trans (hStep₀ p hp) hR
    have h2 : B ≤ K * B := le_mul_of_one_le_left (by positivity) hK1
    exact le_trans h1 h2
  refine ⟨M, R, fun v hv n ↦ ?_⟩
  exact sol_linear_fact_bound sys hlin hsol (by positivity) hB1 hInit hStep n v hv

/-! ## Separation: `1 / (1 - x)` is GPAC-generable but not linear-GPAC -/

private theorem pow_succ_le_fact_add (B : ℕ) : ∀ d : ℕ, (B + 1) ^ d ≤ Nat.factorial (B + d)
  | 0 => by
    simp only [pow_zero, Nat.add_zero]
    exact Nat.factorial_pos B
  | d + 1 => by
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
    have ih := pow_succ_le_fact_add B d
    have h1 : B + 1 ≤ B + d + 1 := by omega
    calc (B + 1) ^ d * (B + 1)
        ≤ Nat.factorial (B + d) * (B + d + 1) := Nat.mul_le_mul ih h1
      _ = (B + d + 1) * Nat.factorial (B + d) := Nat.mul_comm _ _

/-- **Linear vs. nonlinear GPAC separation**:
no affine-linear polynomial ODE system of any dimension can generate the geometric series
`Series.geom` (`1 / (1 - x) = ∑ x^n`), even though `Series.geom` is GPAC-generable
(`isGPAC_geom`). -/
theorem geom_not_linear_gpac :
    ¬ ∃ (sys : PolySys) (W : ℕ → Series) (v : ℕ),
        sys.IsLinear ∧ sys.Solves W ∧ v < sys.length ∧ W v = Series.geom := by
  rintro ⟨sys, W, v, hlin, hsol, hv, hW⟩
  obtain ⟨M, R, hbd⟩ := linear_factorial_bound sys hlin hsol
  let B : ℕ := 2 ^ R
  have hBpos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  -- Choose n large enough that (2^M) * B^n < n!
  -- Using (B + 1)^d ≤ (B + d)! and choosing d so that 2^M * B^B * B^d < (B + 1)^d is awkward;
  -- simpler: for n = K + 1 with K = 2^(M + R + 1), even simpler:
  -- since (2B)^d ≤ (2B + d)!? Better: (2 * B)^k / (2 * B + k)!:
  -- In fact, pick C := 2^M * B^B + 1 and d := C * (2 * B) — wait:
  -- directly use (2 * B)^d * 2^d = (4 * B)^d; simplest: for m = 2*B, (m+1)^d ≤ (m+d)!,
  -- and (m+1)/B ≥ 2 so 2^d * B^d ≤ (m+1)^d ≤ (m+d)!. Choose d so 2^M * B^m < 2^d!
  let m : ℕ := 2 * B
  let d : ℕ := M + R * m + 1
  let n : ℕ := m + d
  have hbound := hbd v hv n
  rw [hW] at hbound
  simp only [Series.geom, abs_one, one_mul] at hbound
  -- Show (2^M * B^n : ℕ) < n!
  have hstrict_nat : 2 ^ M * B ^ n < Nat.factorial n := by
    have h1 : 2 ^ M * B ^ m < 2 ^ d := by
      have hBm : B ^ m = 2 ^ (R * m) := by
        simp only [B, ← pow_mul]
      rw [hBm, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 * B ≤ m + 1 := by omega
    have h3 : (2 * B) ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left h2 d
    have h4 : (m + 1) ^ d ≤ Nat.factorial (m + d) := pow_succ_le_fact_add m d
    have h5 : 2 ^ M * B ^ n = (2 ^ M * B ^ m) * B ^ d := by
      simp only [n, pow_add, mul_assoc]
    have h6 : 2 ^ d * B ^ d = (2 * B) ^ d := (Nat.mul_pow 2 B d).symm
    have hBd_pos : 0 < B ^ d := pow_pos hBpos d
    calc 2 ^ M * B ^ n
        = (2 ^ M * B ^ m) * B ^ d := h5
      _ < 2 ^ d * B ^ d := Nat.mul_lt_mul_of_pos_right h1 hBd_pos
      _ = (2 * B) ^ d := h6
      _ ≤ (m + 1) ^ d := h3
      _ ≤ Nat.factorial (m + d) := h4
  have hstrict_rat : (2 : ℚ) ^ M * ((2 : ℚ) ^ R) ^ n < (Nat.factorial n : ℚ) := by
    have hcast : ((2 ^ M * B ^ n : ℕ) : ℚ) = (2 : ℚ) ^ M * ((2 : ℚ) ^ R) ^ n := by
      simp only [B]
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hstrict_nat
  linarith

end GPACClosure
