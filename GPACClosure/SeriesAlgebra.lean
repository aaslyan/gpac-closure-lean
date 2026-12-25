/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import GPACClosure.Statement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Formal power-series algebra over `ℚ`

Ring laws for the Cauchy product, differentiation and integration identities (Leibniz product
rule, `deriv ∘ integ = id`, `integ ∘ deriv`), powers of zero-constant series, and the general
chain rule and ring-homomorphism properties of formal composition `Series.compZero`.
-/

@[expose] public section

namespace GPACClosure

/-! ## Basic series identities -/

theorem Series.const_zero_at (q : ℚ) : Series.const q 0 = q := rfl

theorem Series.const_succ (q : ℚ) (n : ℕ) : Series.const q (n + 1) = 0 := rfl

theorem Series.add_apply (f g : Series) (n : ℕ) : Series.add f g n = f n + g n := rfl

theorem Series.sub_apply (f g : Series) (n : ℕ) : Series.sub f g n = f n - g n := rfl

theorem Series.mul_apply (f g : Series) (n : ℕ) :
    Series.mul f g n = ∑ j ∈ Finset.range (n + 1), f j * g (n - j) := rfl

theorem Series.deriv_apply (f : Series) (n : ℕ) :
    Series.deriv f n = ((n + 1 : ℕ) : ℚ) * f (n + 1) := rfl

theorem Series.integ_zero (f : Series) : Series.integ f 0 = 0 := rfl

theorem Series.integ_succ (f : Series) (n : ℕ) :
    Series.integ f (n + 1) = f n / ((n + 1 : ℕ) : ℚ) := rfl

/-! ## Cauchy product ring laws -/

/-- Commutativity of the Cauchy product. -/
theorem Series.mul_comm (f g : Series) (n : ℕ) :
    Series.mul f g n = Series.mul g f n := by
  simp only [Series.mul]
  rw [← Finset.sum_range_reflect (fun j ↦ f j * g (n - j)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := by omega
  rw [h1, h2, _root_.mul_comm]

/-- Associativity of the Cauchy product. -/
theorem Series.mul_assoc (f g h : Series) (n : ℕ) :
    Series.mul (Series.mul f g) h n = Series.mul f (Series.mul g h) n := by
  simp only [Series.mul]
  -- Expand LHS: ∑ m ≤ n, (∑ i ≤ m, f i * g (m - i)) * h (n - m)
  have hlhs : (∑ m ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (m + 1), f i * g (m - i)) * h (n - m)) =
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if i ≤ m then f i * (g (m - i) * h (n - m)) else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun i ↦ i ≤ m) = Finset.range (m + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Finset.mul_sum]
  -- Match ∑ m ∈ range (n + 1), (if i ≤ m then ... else 0) with ∑ j ∈ range (n - i + 1), ...
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun m ↦ m - i) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    dsimp only at h
    omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨i + j, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hsub : n - i - (m - i) = n - m := by omega
    rw [hsub]

/-- Left multiplication by `Series.const q` scales every coefficient by `q`. -/
theorem Series.const_mul (q : ℚ) (f : Series) (n : ℕ) :
    Series.mul (Series.const q) f n = q * f n := by
  simp only [Series.mul, Finset.sum_range_succ']
  have h0 : ∑ k ∈ Finset.range n, Series.const q (k + 1) * f (n - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Series.const]
  rw [h0, zero_add, Nat.sub_zero, Series.const_zero_at]

theorem Series.one_mul (f : Series) (n : ℕ) :
    Series.mul (Series.const 1) f n = f n := by
  rw [Series.const_mul, _root_.one_mul]

theorem Series.mul_one (f : Series) (n : ℕ) :
    Series.mul f (Series.const 1) n = f n := by
  rw [Series.mul_comm, Series.one_mul]

theorem Series.zero_mul (f : Series) (n : ℕ) :
    Series.mul (Series.const 0) f n = 0 := by
  rw [Series.const_mul]; ring

theorem Series.mul_zero (f : Series) (n : ℕ) :
    Series.mul f (Series.const 0) n = 0 := by
  rw [Series.mul_comm, Series.zero_mul]

theorem Series.mul_add (f g h : Series) (n : ℕ) :
    Series.mul f (Series.add g h) n = Series.mul f g n + Series.mul f h n := by
  simp only [Series.mul, Series.add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem Series.add_mul (f g h : Series) (n : ℕ) :
    Series.mul (Series.add f g) h n = Series.mul f h n + Series.mul g h n := by
  rw [Series.mul_comm, Series.mul_add, Series.mul_comm h f, Series.mul_comm h g]

theorem Series.mul_sub (f g h : Series) (n : ℕ) :
    Series.mul f (Series.sub g h) n = Series.mul f g n - Series.mul f h n := by
  simp only [Series.mul, Series.sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem Series.sub_mul (f g h : Series) (n : ℕ) :
    Series.mul (Series.sub f g) h n = Series.mul f h n - Series.mul g h n := by
  rw [Series.mul_comm, Series.mul_sub, Series.mul_comm h f, Series.mul_comm h g]

/-- The degree-`n` coefficient of `f · g` depends only on coefficients of `f` and `g` at indices `≤ n`. -/
theorem Series.mul_congr_le {f₁ f₂ g₁ g₂ : Series} {n : ℕ}
    (hf : ∀ i ≤ n, f₁ i = f₂ i) (hg : ∀ i ≤ n, g₁ i = g₂ i) :
    Series.mul f₁ g₁ n = Series.mul f₂ g₂ n := by
  simp only [Series.mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hf j (by omega), hg (n - j) (by omega)]

/-! ## Formal differentiation and integration -/

theorem Series.deriv_const (q : ℚ) (n : ℕ) : Series.deriv (Series.const q) n = 0 := by
  simp [Series.deriv, Series.const]

theorem Series.deriv_varX (n : ℕ) : Series.deriv Series.varX n = Series.const 1 n := by
  cases n with
  | zero => simp [Series.deriv, Series.varX, Series.const]
  | succ k => simp [Series.deriv, Series.varX, Series.const]

theorem Series.deriv_add (f g : Series) (n : ℕ) :
    Series.deriv (Series.add f g) n = Series.deriv f n + Series.deriv g n := by
  simp only [Series.deriv, Series.add]
  ring

theorem Series.deriv_sub (f g : Series) (n : ℕ) :
    Series.deriv (Series.sub f g) n = Series.deriv f n - Series.deriv g n := by
  simp only [Series.deriv, Series.sub]
  ring

theorem Series.deriv_integ (f : Series) (n : ℕ) :
    Series.deriv (Series.integ f) n = f n := by
  simp only [Series.deriv, Series.integ]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-- **Leibniz product rule** for formal power series: `(f · g)' = f' · g + f · g'`. -/
theorem Series.deriv_mul (f g : Series) (n : ℕ) :
    Series.deriv (Series.mul f g) n =
      Series.mul (Series.deriv f) g n + Series.mul f (Series.deriv g) n := by
  simp only [Series.deriv, Series.mul]
  rw [Finset.mul_sum]
  have hsplit : (∑ j ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℚ) * (f j * g (n + 1 - j))) =
      (∑ j ∈ Finset.range (n + 2), (j : ℚ) * f j * g (n + 1 - j)) +
      (∑ j ∈ Finset.range (n + 2), f j * (((n + 1 - j : ℕ) : ℚ) * g (n + 1 - j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hnat : (j : ℚ) + ((n + 1 - j : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)
    calc ((n + 1 : ℕ) : ℚ) * (f j * g (n + 1 - j))
        = ((j : ℚ) + ((n + 1 - j : ℕ) : ℚ)) * (f j * g (n + 1 - j)) := by rw [hnat]
      _ = (j : ℚ) * f j * g (n + 1 - j) + f j * (((n + 1 - j : ℕ) : ℚ) * g (n + 1 - j)) := by
          ring
  rw [hsplit]
  have hfirst : (∑ j ∈ Finset.range (n + 2), (j : ℚ) * f j * g (n + 1 - j)) =
      ∑ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℚ) * f (j + 1)) * g (n - j) := by
    rw [Finset.sum_range_succ']
    have hz : ((0 : ℕ) : ℚ) * f 0 * g (n + 1 - 0) = 0 := by norm_num
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub]
  have hsecond : (∑ j ∈ Finset.range (n + 2), f j * (((n + 1 - j : ℕ) : ℚ) * g (n + 1 - j))) =
      ∑ j ∈ Finset.range (n + 1), f j * (((n - j + 1 : ℕ) : ℚ) * g (n - j + 1)) := by
    rw [Finset.sum_range_succ]
    have hz : f (n + 1) * (((n + 1 - (n + 1) : ℕ) : ℚ) * g (n + 1 - (n + 1))) = 0 := by
      rw [Nat.sub_self]; norm_num
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : n + 1 - j = n - j + 1 := by omega
    rw [hsub]
  rw [hfirst, hsecond]

/-- Two series with the same constant term and the same derivative are equal. -/
theorem Series.eq_of_zero_of_deriv {f g : Series}
    (h0 : f 0 = g 0) (hd : ∀ n, Series.deriv f n = Series.deriv g n) :
    f = g := by
  funext n
  cases n with
  | zero => exact h0
  | succ k =>
    have h := hd k
    simp only [Series.deriv] at h
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne h

/-! ## Powers of zero-constant series and formal composition (`Series.compZero`) -/

theorem Series.shiftZero_zero (g : Series) : Series.shiftZero g 0 = 0 := rfl

theorem Series.shiftZero_succ (g : Series) (n : ℕ) :
    Series.shiftZero g (n + 1) = g (n + 1) := rfl

theorem Series.deriv_shiftZero (g : Series) (n : ℕ) :
    Series.deriv (Series.shiftZero g) n = Series.deriv g n := rfl

theorem Series.pow_zero (g : Series) : Series.pow g 0 = Series.const 1 := rfl

theorem Series.pow_succ (g : Series) (k : ℕ) :
    Series.pow g (k + 1) = Series.mul (Series.pow g k) g := rfl

theorem Series.pow_add (g : Series) (r s : ℕ) (n : ℕ) :
    Series.pow g (r + s) n = Series.mul (Series.pow g r) (Series.pow g s) n := by
  induction s generalizing n with
  | zero =>
    rw [Nat.add_zero, Series.pow_zero, Series.mul_one]
  | succ s ih =>
    rw [Nat.add_succ, Series.pow_succ, Series.pow_succ]
    have h1 : Series.mul (Series.pow g (r + s)) g n =
        Series.mul (Series.mul (Series.pow g r) (Series.pow g s)) g n :=
      Series.mul_congr_le (fun i _ ↦ ih i) (fun _ _ ↦ rfl)
    rw [h1, Series.mul_assoc]

/-- If `g 0 = 0`, then `(g ^ r)_n = 0` whenever `n < r`. -/
theorem Series.pow_eq_zero_of_lt {g : Series} (hg0 : g 0 = 0) :
    ∀ {r n : ℕ}, n < r → Series.pow g r n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, n, h => by
    rw [Series.pow_succ, Series.mul_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases hjr : j < r
    · rw [Series.pow_eq_zero_of_lt hg0 hjr]; ring
    · have hnj : n - j = 0 := by omega
      rw [hnj, hg0]; ring

theorem Series.pow_shiftZero_eq_zero_of_lt (g : Series) {r n : ℕ} (h : n < r) :
    Series.pow (Series.shiftZero g) r n = 0 :=
  Series.pow_eq_zero_of_lt (Series.shiftZero_zero g) h

/-- Power rule: `(g ^ (r + 1))' = (r + 1) · (g' · g ^ r)`. -/
theorem Series.deriv_pow (g : Series) : ∀ (r n : ℕ),
    Series.deriv (Series.pow g (r + 1)) n =
      ((r + 1 : ℕ) : ℚ) * Series.mul (Series.deriv g) (Series.pow g r) n
  | 0, n => by
    have hpow1 : Series.pow g 1 = g := by
      funext k
      rw [Series.pow_succ, Series.pow_zero, Series.one_mul]
    rw [hpow1, Series.pow_zero, Series.mul_one]
    simp
  | r + 1, n => by
    rw [Series.pow_succ, Series.deriv_mul]
    have h1 : Series.mul (Series.deriv (Series.pow g (r + 1))) g n =
        ((r + 1 : ℕ) : ℚ) * Series.mul (Series.deriv g) (Series.pow g (r + 1)) n := by
      calc Series.mul (Series.deriv (Series.pow g (r + 1))) g n
          = ∑ j ∈ Finset.range (n + 1),
              (((r + 1 : ℕ) : ℚ) * Series.mul (Series.deriv g) (Series.pow g r) j) * g (n - j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Series.deriv_pow g r j]
        _ = ((r + 1 : ℕ) : ℚ) * Series.mul (Series.mul (Series.deriv g) (Series.pow g r)) g n := by
            simp only [Series.mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by
              ring_nf
        _ = ((r + 1 : ℕ) : ℚ) * Series.mul (Series.deriv g) (Series.pow g (r + 1)) n := by
            rw [Series.mul_assoc, ← Series.pow_succ]
    rw [h1, Series.mul_comm (Series.pow g (r + 1)) (Series.deriv g)]
    push_cast
    ring

/-- Truncation invariance of `Series.compZero`: for any `M ≥ n`, summing up to `M` gives
the same degree-`n` coefficient. -/
theorem Series.compZero_eq_sum (f g : Series) {M n : ℕ} (h : n ≤ M) :
    Series.compZero f g n =
      ∑ r ∈ Finset.range (M + 1), f r * Series.pow (Series.shiftZero g) r n := by
  simp only [Series.compZero]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_
  rw [Finset.mem_range] at hr hnot
  rw [Series.pow_shiftZero_eq_zero_of_lt g (by omega)]; ring

theorem Series.compZero_zero (f g : Series) :
    Series.compZero f g 0 = f 0 := by
  simp [Series.compZero, Series.pow, Series.const]

theorem Series.compZero_const (q : ℚ) (g : Series) (n : ℕ) :
    Series.compZero (Series.const q) g n = Series.const q n := by
  simp only [Series.compZero, Finset.sum_range_succ']
  have h0 : ∑ r ∈ Finset.range n,
      Series.const q (r + 1) * Series.pow (Series.shiftZero g) (r + 1) n = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Series.const]
  rw [h0, zero_add, Series.const_zero_at, Series.pow_zero]
  cases n with
  | zero => simp [Series.const]
  | succ k => simp [Series.const]

theorem Series.compZero_varX_left (g : Series) (n : ℕ) :
    Series.compZero Series.varX g n = Series.shiftZero g n := by
  cases n with
  | zero => simp [Series.compZero, Series.varX, Series.shiftZero]
  | succ k =>
    rw [Series.compZero, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ r ∈ Finset.range k,
        Series.varX (r + 1 + 1) * Series.pow (Series.shiftZero g) (r + 1 + 1) (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [Series.varX]
    rw [h0, zero_add]
    have hv0 : Series.varX 0 = 0 := rfl
    have hv1 : Series.varX 1 = 1 := rfl
    have hpow1 : Series.pow (Series.shiftZero g) 1 (k + 1) = Series.shiftZero g (k + 1) := by
      rw [Series.pow_succ, Series.pow_zero, Series.one_mul]
    rw [hv0, hv1, hpow1]; ring

theorem Series.compZero_add (f h g : Series) (n : ℕ) :
    Series.compZero (Series.add f h) g n =
      Series.compZero f g n + Series.compZero h g n := by
  simp only [Series.compZero, Series.add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

theorem Series.compZero_sub (f h g : Series) (n : ℕ) :
    Series.compZero (Series.sub f h) g n =
      Series.compZero f g n - Series.compZero h g n := by
  simp only [Series.compZero, Series.sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Ring-homomorphism law for composition: `(f · h) ∘ (g - g(0)) = (f ∘ (g - g(0))) · (h ∘ (g - g(0)))`. -/
theorem Series.compZero_mul (f h g : Series) (n : ℕ) :
    Series.compZero (Series.mul f h) g n =
      Series.mul (Series.compZero f g) (Series.compZero h g) n := by
  let S := Series.shiftZero g
  change ∑ m ∈ Finset.range (n + 1), (Series.mul f h m) * Series.pow S m n =
      ∑ j ∈ Finset.range (n + 1), Series.compZero f g j * Series.compZero h g (n - j)
  -- Expand RHS using compZero_eq_sum with upper bound n
  have hrhs : (∑ j ∈ Finset.range (n + 1), Series.compZero f g j * Series.compZero h g (n - j)) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        f r * h s * Series.pow S (r + s) n := by
    have h1 : (∑ j ∈ Finset.range (n + 1), Series.compZero f g j * Series.compZero h g (n - j)) =
        ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          (f r * h s) * (Series.pow S r j * Series.pow S s (n - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Series.compZero_eq_sum f g (M := n) (by omega),
          Series.compZero_eq_sum h g (M := n) (by omega),
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, ← Series.mul_apply, ← Series.pow_add]
  rw [hrhs]
  -- Expand LHS by splitting m = r + s
  have hlhs : (∑ m ∈ Finset.range (n + 1), (Series.mul f h m) * Series.pow S m n) =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        f r * h s * Series.pow S (r + s) n := by
    have h1 : (∑ m ∈ Finset.range (n + 1), (Series.mul f h m) * Series.pow S m n) =
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if r ≤ m then f r * h (m - r) * Series.pow S m n else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      simp only [Series.mul, Finset.sum_mul]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (n + 1)).filter (fun r ↦ r ≤ m) = Finset.range (m + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun m ↦ m - r) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      dsimp only at h
      omega
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_range] at hs
      refine ⟨r + s, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hadd : r + (m - r) = m := by omega
      rw [hadd]
  rw [hlhs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot ↦ ?_
  rw [Finset.mem_range] at hs hnot
  rw [Series.pow_shiftZero_eq_zero_of_lt g (by omega)]; ring

/-- **General chain rule** for formal power-series composition:
`(f ∘ (g - g(0)))' = g' · (f' ∘ (g - g(0)))`. -/
theorem Series.compZero_deriv (f g : Series) (n : ℕ) :
    Series.deriv (Series.compZero f g) n =
      Series.mul (Series.deriv g) (Series.compZero (Series.deriv f) g) n := by
  let S := Series.shiftZero g
  rw [Series.deriv_apply, Series.compZero, Finset.sum_range_succ']
  have h0 : f 0 * Series.pow S 0 (n + 1) = 0 := by
    simp [Series.pow, Series.const]
  rw [h0, add_zero, Finset.mul_sum]
  have hterm : (∑ r ∈ Finset.range (n + 1),
      ((n + 1 : ℕ) : ℚ) * (f (r + 1) * Series.pow S (r + 1) (n + 1))) =
      ∑ r ∈ Finset.range (n + 1),
        Series.deriv f r * Series.mul (Series.deriv g) (Series.pow S r) n := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hd : ((n + 1 : ℕ) : ℚ) * Series.pow S (r + 1) (n + 1) =
        Series.deriv (Series.pow S (r + 1)) n := rfl
    calc ((n + 1 : ℕ) : ℚ) * (f (r + 1) * Series.pow S (r + 1) (n + 1))
        = f (r + 1) * (((n + 1 : ℕ) : ℚ) * Series.pow S (r + 1) (n + 1)) := by ring
      _ = f (r + 1) * Series.deriv (Series.pow S (r + 1)) n := by rw [hd]
      _ = f (r + 1) * (((r + 1 : ℕ) : ℚ) * Series.mul (Series.deriv S) (Series.pow S r) n) := by
          rw [Series.deriv_pow S r n]
      _ = (((r + 1 : ℕ) : ℚ) * f (r + 1)) * Series.mul (Series.deriv g) (Series.pow S r) n := by
          have hdS : Series.deriv S = Series.deriv g := funext (Series.deriv_shiftZero g)
          rw [hdS]; ring
      _ = Series.deriv f r * Series.mul (Series.deriv g) (Series.pow S r) n := rfl
  rw [hterm]
  have hexp : (∑ r ∈ Finset.range (n + 1),
      Series.deriv f r * Series.mul (Series.deriv g) (Series.pow S r) n) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        Series.deriv g j * (Series.deriv f r * Series.pow S r (n - j)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Series.mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_comm, Series.mul_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.mul_sum, ← Series.compZero_eq_sum (Series.deriv f) g (M := n) (by omega)]

theorem Series.compZero_congr_left {f₁ f₂ : Series} (g : Series) (h : ∀ m, f₁ m = f₂ m) (n : ℕ) :
    Series.compZero f₁ g n = Series.compZero f₂ g n := by
  have hfeq : f₁ = f₂ := funext h
  rw [hfeq]

theorem Series.compZero_congr_right (f : Series) {g₁ g₂ : Series} (h : ∀ m, g₁ m = g₂ m) (n : ℕ) :
    Series.compZero f g₁ n = Series.compZero f g₂ n := by
  have hgeq : g₁ = g₂ := funext h
  rw [hgeq]

/-! ## Polynomial expression lemmas -/

/-- At degree `n`, `e.eval W n` depends only on `W u m` for `u < k` and `m ≤ n`. -/
theorem PolyExpr.eval_congr_le {k n : ℕ} {W₁ W₂ : ℕ → Series}
    (hW : ∀ u < k, ∀ m ≤ n, W₁ u m = W₂ u m) :
    ∀ (e : PolyExpr), e.WF k → ∀ m ≤ n, e.eval W₁ m = e.eval W₂ m
  | .var i, hWF, m, hm => hW i hWF m hm
  | .const _, _, _, _ => rfl
  | .add a b, hWF, m, hm => by
    simp only [PolyExpr.eval, Series.add]
    rw [PolyExpr.eval_congr_le hW a hWF.1 m hm, PolyExpr.eval_congr_le hW b hWF.2 m hm]
  | .sub a b, hWF, m, hm => by
    simp only [PolyExpr.eval, Series.sub]
    rw [PolyExpr.eval_congr_le hW a hWF.1 m hm, PolyExpr.eval_congr_le hW b hWF.2 m hm]
  | .mul a b, hWF, m, hm => by
    simp only [PolyExpr.eval]
    exact Series.mul_congr_le
      (fun j hj ↦ PolyExpr.eval_congr_le hW a hWF.1 j (le_trans hj hm))
      (fun j hj ↦ PolyExpr.eval_congr_le hW b hWF.2 j (le_trans hj hm))

theorem PolyExpr.eval_congr {k : ℕ} {W₁ W₂ : ℕ → Series}
    (hW : ∀ u < k, W₁ u = W₂ u) (e : PolyExpr) (hWF : e.WF k) :
    e.eval W₁ = e.eval W₂ :=
  funext fun n ↦ PolyExpr.eval_congr_le (fun u hu m _ ↦ congrFun (hW u hu) m) e hWF n le_rfl

theorem PolyExpr.wf_mono {n m : ℕ} (hnm : n ≤ m) :
    ∀ {e : PolyExpr}, e.WF n → e.WF m
  | .var _, h => Nat.lt_of_lt_of_le h hnm
  | .const _, _ => trivial
  | .add _ _, h => ⟨PolyExpr.wf_mono hnm h.1, PolyExpr.wf_mono hnm h.2⟩
  | .sub _ _, h => ⟨PolyExpr.wf_mono hnm h.1, PolyExpr.wf_mono hnm h.2⟩
  | .mul _ _, h => ⟨PolyExpr.wf_mono hnm h.1, PolyExpr.wf_mono hnm h.2⟩

theorem PolyExpr.shiftVars_wf {n offset : ℕ} :
    ∀ {e : PolyExpr}, e.WF n → (e.shiftVars offset).WF (n + offset)
  | .var _, h => Nat.add_lt_add_right h offset
  | .const _, _ => trivial
  | .add _ _, h => ⟨PolyExpr.shiftVars_wf h.1, PolyExpr.shiftVars_wf h.2⟩
  | .sub _ _, h => ⟨PolyExpr.shiftVars_wf h.1, PolyExpr.shiftVars_wf h.2⟩
  | .mul _ _, h => ⟨PolyExpr.shiftVars_wf h.1, PolyExpr.shiftVars_wf h.2⟩

theorem PolyExpr.eval_shiftVars (offset : ℕ) (W : ℕ → Series) :
    ∀ (e : PolyExpr), (e.shiftVars offset).eval W = e.eval (fun i ↦ W (i + offset))
  | .var _ => rfl
  | .const _ => rfl
  | .add a b => by
    simp only [PolyExpr.shiftVars, PolyExpr.eval, PolyExpr.eval_shiftVars offset W a,
      PolyExpr.eval_shiftVars offset W b]
  | .sub a b => by
    simp only [PolyExpr.shiftVars, PolyExpr.eval, PolyExpr.eval_shiftVars offset W a,
      PolyExpr.eval_shiftVars offset W b]
  | .mul a b => by
    simp only [PolyExpr.shiftVars, PolyExpr.eval, PolyExpr.eval_shiftVars offset W a,
      PolyExpr.eval_shiftVars offset W b]

/-- Evaluating a polynomial expression commutes with formal composition `Series.compZero _ g`. -/
theorem PolyExpr.eval_compZero (W : ℕ → Series) (g : Series) :
    ∀ (e : PolyExpr) (n : ℕ),
      Series.compZero (e.eval W) g n = e.eval (fun u ↦ Series.compZero (W u) g) n
  | .var _, _ => rfl
  | .const q, n => Series.compZero_const q g n
  | .add a b, n => by
    simp only [PolyExpr.eval, Series.add]
    rw [Series.compZero_add, PolyExpr.eval_compZero W g a n, PolyExpr.eval_compZero W g b n]
  | .sub a b, n => by
    simp only [PolyExpr.eval, Series.sub]
    rw [Series.compZero_sub, PolyExpr.eval_compZero W g a n, PolyExpr.eval_compZero W g b n]
  | .mul a b, n => by
    simp only [PolyExpr.eval]
    rw [Series.compZero_mul]
    exact Series.mul_congr_le
      (fun j _ ↦ PolyExpr.eval_compZero W g a j)
      (fun j _ ↦ PolyExpr.eval_compZero W g b j)

end GPACClosure
