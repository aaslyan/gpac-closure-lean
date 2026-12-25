/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import GPACClosure.PolyODE
import Mathlib.Tactic

/-!
# Closure of `IsGPAC` under arithmetic, calculus, reciprocals, and composition

We prove that the class `IsGPAC` of polynomial-ODE generable formal power series is closed under:
* addition (`isGPAC_add`), subtraction (`isGPAC_sub`), and Cauchy multiplication (`isGPAC_mul`);
* formal integration (`isGPAC_integ`) and formal differentiation (`isGPAC_deriv`);
* reciprocals (`isGPAC_inv`, when `f 0 ≠ 0`);
* formal composition `Series.compZero` (`isGPAC_compZero`).
-/

@[expose] public section

namespace GPACClosure

/-! ## System combinators: disjoint union and single-equation extension -/

/-- Disjoint union of two polynomial ODE systems, shifting the variable indices of `sys₂`
by `sys₁.length`. -/
def concatSys (sys₁ sys₂ : PolySys) : PolySys :=
  sys₁ ++ sys₂.map (fun p ↦ (p.1, p.2.shiftVars sys₁.length))

/-- Combined state vector for `concatSys sys₁ sys₂`. -/
def concatState (n₁ : ℕ) (W₁ W₂ : ℕ → Series) : ℕ → Series :=
  fun u ↦ if u < n₁ then W₁ u else W₂ (u - n₁)

theorem concatSys_length (sys₁ sys₂ : PolySys) :
    (concatSys sys₁ sys₂).length = sys₁.length + sys₂.length := by
  simp [concatSys]

theorem concatSys_wf {sys₁ sys₂ : PolySys} (h₁ : sys₁.WF) (h₂ : sys₂.WF) :
    (concatSys sys₁ sys₂).WF := by
  intro p hp
  rw [concatSys_length]
  simp only [concatSys, List.mem_append, List.mem_map] at hp
  rcases hp with hp₁ | ⟨q, hq, rfl⟩
  · exact PolyExpr.wf_mono (Nat.le_add_right _ _) (h₁ p hp₁)
  · have hqwf := PolyExpr.shiftVars_wf (offset := sys₁.length) (h₂ q hq)
    exact PolyExpr.wf_mono (by omega) hqwf

theorem concatSys_solves {sys₁ sys₂ : PolySys} {W₁ W₂ : ℕ → Series}
    (h₁wf : sys₁.WF) (h₂wf : sys₂.WF) (h₁ : sys₁.Solves W₁) (h₂ : sys₂.Solves W₂) :
    (concatSys sys₁ sys₂).Solves (concatState sys₁.length W₁ W₂) := by
  intro v hv
  rw [concatSys_length] at hv
  by_cases hlt : v < sys₁.length
  · have hget : (concatSys sys₁ sys₂)[v]'(by rw [concatSys_length]; exact hv) = sys₁[v] := by
      simp [concatSys, List.getElem_append_left hlt]
    rw [hget]
    have hst : concatState sys₁.length W₁ W₂ v = W₁ v := by simp [concatState, hlt]
    rw [hst]
    refine ⟨(h₁ v hlt).1, fun n ↦ ?_⟩
    rw [(h₁ v hlt).2 n]
    have hev : sys₁[v].2.eval W₁ = sys₁[v].2.eval (concatState sys₁.length W₁ W₂) :=
      PolyExpr.eval_congr (fun u hu ↦ by simp [concatState, hu]) sys₁[v].2
        (h₁wf sys₁[v] (List.getElem_mem hlt))
    rw [hev]
  · have hv₂ : v - sys₁.length < sys₂.length := by omega
    have hget : (concatSys sys₁ sys₂)[v]'(by rw [concatSys_length]; exact hv) =
        (sys₂[v - sys₁.length].1, sys₂[v - sys₁.length].2.shiftVars sys₁.length) := by
      simp [concatSys, List.getElem_append_right (Nat.le_of_not_lt hlt)]
    rw [hget]
    have hst : concatState sys₁.length W₁ W₂ v = W₂ (v - sys₁.length) := by
      simp [concatState, hlt]
    rw [hst]
    refine ⟨(h₂ (v - sys₁.length) hv₂).1, fun n ↦ ?_⟩
    rw [(h₂ (v - sys₁.length) hv₂).2 n, PolyExpr.eval_shiftVars]
    have hev : sys₂[v - sys₁.length].2.eval W₂ =
        sys₂[v - sys₁.length].2.eval (fun i ↦ concatState sys₁.length W₁ W₂ (i + sys₁.length)) :=
      PolyExpr.eval_congr
        (fun u _ ↦ by simp [concatState, show ¬ (u + sys₁.length < sys₁.length) by omega])
        sys₂[v - sys₁.length].2 (h₂wf sys₂[v - sys₁.length] (List.getElem_mem hv₂))
    rw [hev]

/-- Extend a state vector `W` of length `n` with one new component `h` at index `n`. -/
def extendState (n : ℕ) (W : ℕ → Series) (h : Series) : ℕ → Series :=
  fun u ↦ if u < n then W u else h

theorem extendSys_wf {sys : PolySys} (hwf : sys.WF) (a : ℚ) (P : PolyExpr)
    (hP : P.WF (sys.length + 1)) :
    (sys ++ [(a, P)]).WF := by
  intro p hp
  simp only [List.length_append, List.length_singleton]
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact PolyExpr.wf_mono (Nat.le_succ _) (hwf p hp)
  · exact hP

theorem extendSys_solves {sys : PolySys} {W : ℕ → Series} (hwf : sys.WF) (hW : sys.Solves W)
    {a : ℚ} {P : PolyExpr} {h : Series}
    (h0 : h 0 = a) (hd : ∀ n, Series.deriv h n = P.eval (extendState sys.length W h) n) :
    (sys ++ [(a, P)]).Solves (extendState sys.length W h) := by
  intro v hv
  simp only [List.length_append, List.length_singleton] at hv
  by_cases hlt : v < sys.length
  · have hget : (sys ++ [(a, P)])[v]'(by simp; omega) = sys[v] := by
      simp [List.getElem_append_left hlt]
    rw [hget]
    have hst : extendState sys.length W h v = W v := by simp [extendState, hlt]
    rw [hst]
    refine ⟨(hW v hlt).1, fun n ↦ ?_⟩
    rw [(hW v hlt).2 n]
    have hev : sys[v].2.eval W = sys[v].2.eval (extendState sys.length W h) :=
      PolyExpr.eval_congr (fun u hu ↦ by simp [extendState, hu]) sys[v].2
        (hwf sys[v] (List.getElem_mem hlt))
    rw [hev]
  · have hveq : v = sys.length := by omega
    subst hveq
    have hget : (sys ++ [(a, P)])[sys.length]'(by simp) = (a, P) := by
      simp [List.getElem_append_right (le_refl _)]
    rw [hget]
    have hst : extendState sys.length W h sys.length = h := by simp [extendState]
    rw [hst]
    exact ⟨h0, hd⟩

/-! ## Differential-integral ring closure -/

/-- `IsGPAC` is closed under addition `Series.add`. -/
theorem isGPAC_add {f g : Series} (hf : IsGPAC f) (hg : IsGPAC g) :
    IsGPAC (Series.add f g) := by
  rcases hf with ⟨sys₁, W₁, v₁, hwf₁, hsol₁, hv₁, rfl⟩
  rcases hg with ⟨sys₂, W₂, v₂, hwf₂, hsol₂, hv₂, rfl⟩
  let S := concatSys sys₁ sys₂
  let W := concatState sys₁.length W₁ W₂
  let P : PolyExpr := .add sys₁[v₁].2 (sys₂[v₂].2.shiftVars sys₁.length)
  have hSwf : S.WF := concatSys_wf hwf₁ hwf₂
  have hSsol : S.Solves W := concatSys_solves hwf₁ hwf₂ hsol₁ hsol₂
  have hPwf : P.WF (S.length + 1) := by
    rw [concatSys_length]
    refine ⟨PolyExpr.wf_mono (by omega) (hwf₁ sys₁[v₁] (List.getElem_mem hv₁)), ?_⟩
    have hs := PolyExpr.shiftVars_wf (offset := sys₁.length) (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
    exact PolyExpr.wf_mono (by omega) hs
  have hPwfS : P.WF S.length := by
    rw [concatSys_length]
    refine ⟨PolyExpr.wf_mono (by omega) (hwf₁ sys₁[v₁] (List.getElem_mem hv₁)), ?_⟩
    have hs := PolyExpr.shiftVars_wf (offset := sys₁.length) (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
    exact PolyExpr.wf_mono (by omega) hs
  refine ⟨S ++ [(W₁ v₁ 0 + W₂ v₂ 0, P)], extendState S.length W (Series.add (W₁ v₁) (W₂ v₂)),
    S.length, extendSys_wf hSwf _ P hPwf, ?_, by simp, by simp [extendState]⟩
  refine extendSys_solves hSwf hSsol rfl fun n ↦ ?_
  have hext : P.eval (extendState S.length W (Series.add (W₁ v₁) (W₂ v₂))) = P.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [extendState, hu]) P hPwfS
  rw [hext, Series.deriv_add, (hsol₁ v₁ hv₁).2 n, (hsol₂ v₂ hv₂).2 n]
  simp only [P, PolyExpr.eval, Series.add, PolyExpr.eval_shiftVars]
  have h1 : sys₁[v₁].2.eval W₁ = sys₁[v₁].2.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [W, concatState, hu]) sys₁[v₁].2
      (hwf₁ sys₁[v₁] (List.getElem_mem hv₁))
  have h2 : sys₂[v₂].2.eval W₂ = sys₂[v₂].2.eval (fun i ↦ W (i + sys₁.length)) :=
    PolyExpr.eval_congr
      (fun u _ ↦ by simp [W, concatState, show ¬ (u + sys₁.length < sys₁.length) by omega])
      sys₂[v₂].2 (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
  rw [h1, h2]

/-- `IsGPAC` is closed under subtraction `Series.sub`. -/
theorem isGPAC_sub {f g : Series} (hf : IsGPAC f) (hg : IsGPAC g) :
    IsGPAC (Series.sub f g) := by
  rcases hf with ⟨sys₁, W₁, v₁, hwf₁, hsol₁, hv₁, rfl⟩
  rcases hg with ⟨sys₂, W₂, v₂, hwf₂, hsol₂, hv₂, rfl⟩
  let S := concatSys sys₁ sys₂
  let W := concatState sys₁.length W₁ W₂
  let P : PolyExpr := .sub sys₁[v₁].2 (sys₂[v₂].2.shiftVars sys₁.length)
  have hSwf : S.WF := concatSys_wf hwf₁ hwf₂
  have hSsol : S.Solves W := concatSys_solves hwf₁ hwf₂ hsol₁ hsol₂
  have hPwfS : P.WF S.length := by
    rw [concatSys_length]
    refine ⟨PolyExpr.wf_mono (by omega) (hwf₁ sys₁[v₁] (List.getElem_mem hv₁)), ?_⟩
    have hs := PolyExpr.shiftVars_wf (offset := sys₁.length) (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
    exact PolyExpr.wf_mono (by omega) hs
  refine ⟨S ++ [(W₁ v₁ 0 - W₂ v₂ 0, P)], extendState S.length W (Series.sub (W₁ v₁) (W₂ v₂)),
    S.length, extendSys_wf hSwf _ P (PolyExpr.wf_mono (Nat.le_succ _) hPwfS), ?_,
    by simp, by simp [extendState]⟩
  refine extendSys_solves hSwf hSsol rfl fun n ↦ ?_
  have hext : P.eval (extendState S.length W (Series.sub (W₁ v₁) (W₂ v₂))) = P.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [extendState, hu]) P hPwfS
  rw [hext, Series.deriv_sub, (hsol₁ v₁ hv₁).2 n, (hsol₂ v₂ hv₂).2 n]
  simp only [P, PolyExpr.eval, Series.sub, PolyExpr.eval_shiftVars]
  have h1 : sys₁[v₁].2.eval W₁ = sys₁[v₁].2.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [W, concatState, hu]) sys₁[v₁].2
      (hwf₁ sys₁[v₁] (List.getElem_mem hv₁))
  have h2 : sys₂[v₂].2.eval W₂ = sys₂[v₂].2.eval (fun i ↦ W (i + sys₁.length)) :=
    PolyExpr.eval_congr
      (fun u _ ↦ by simp [W, concatState, show ¬ (u + sys₁.length < sys₁.length) by omega])
      sys₂[v₂].2 (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
  rw [h1, h2]

/-- `IsGPAC` is closed under Cauchy multiplication `Series.mul`. -/
theorem isGPAC_mul {f g : Series} (hf : IsGPAC f) (hg : IsGPAC g) :
    IsGPAC (Series.mul f g) := by
  rcases hf with ⟨sys₁, W₁, v₁, hwf₁, hsol₁, hv₁, rfl⟩
  rcases hg with ⟨sys₂, W₂, v₂, hwf₂, hsol₂, hv₂, rfl⟩
  let S := concatSys sys₁ sys₂
  let W := concatState sys₁.length W₁ W₂
  let P : PolyExpr :=
    .add (.mul sys₁[v₁].2 (.var (v₂ + sys₁.length)))
         (.mul (.var v₁) (sys₂[v₂].2.shiftVars sys₁.length))
  have hSwf : S.WF := concatSys_wf hwf₁ hwf₂
  have hSsol : S.Solves W := concatSys_solves hwf₁ hwf₂ hsol₁ hsol₂
  have hPwfS : P.WF S.length := by
    rw [concatSys_length]
    refine ⟨⟨PolyExpr.wf_mono (by omega) (hwf₁ sys₁[v₁] (List.getElem_mem hv₁)), by
        simp [PolyExpr.WF]; omega⟩,
      ⟨by simp [PolyExpr.WF]; omega, ?_⟩⟩
    have hs := PolyExpr.shiftVars_wf (offset := sys₁.length) (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
    exact PolyExpr.wf_mono (by omega) hs
  have hmul0 : Series.mul (W₁ v₁) (W₂ v₂) 0 = W₁ v₁ 0 * W₂ v₂ 0 := by
    simp [Series.mul]
  refine ⟨S ++ [(W₁ v₁ 0 * W₂ v₂ 0, P)], extendState S.length W (Series.mul (W₁ v₁) (W₂ v₂)),
    S.length, extendSys_wf hSwf _ P (PolyExpr.wf_mono (Nat.le_succ _) hPwfS), ?_,
    by simp, by simp [extendState]⟩
  refine extendSys_solves hSwf hSsol hmul0 fun n ↦ ?_
  have hext : P.eval (extendState S.length W (Series.mul (W₁ v₁) (W₂ v₂))) = P.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [extendState, hu]) P hPwfS
  rw [hext, Series.deriv_mul]
  simp only [P, PolyExpr.eval, Series.add, PolyExpr.eval_shiftVars]
  have h1 : sys₁[v₁].2.eval W₁ = sys₁[v₁].2.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [W, concatState, hu]) sys₁[v₁].2
      (hwf₁ sys₁[v₁] (List.getElem_mem hv₁))
  have h2 : sys₂[v₂].2.eval W₂ = sys₂[v₂].2.eval (fun i ↦ W (i + sys₁.length)) :=
    PolyExpr.eval_congr
      (fun u _ ↦ by simp [W, concatState, show ¬ (u + sys₁.length < sys₁.length) by omega])
      sys₂[v₂].2 (hwf₂ sys₂[v₂] (List.getElem_mem hv₂))
  have hW₁ : W v₁ = W₁ v₁ := by simp [W, concatState, hv₁]
  have hW₂ : W (v₂ + sys₁.length) = W₂ v₂ := by
    simp [W, concatState, show ¬ (v₂ + sys₁.length < sys₁.length) by omega]
  have hd₁ : Series.deriv (W₁ v₁) = sys₁[v₁].2.eval W := by
    rw [← h1]; exact funext (hsol₁ v₁ hv₁).2
  have hd₂ : Series.deriv (W₂ v₂) = sys₂[v₂].2.eval (fun i ↦ W (i + sys₁.length)) := by
    rw [← h2]; exact funext (hsol₂ v₂ hv₂).2
  rw [hW₁, hW₂, hd₁, hd₂]

/-- `IsGPAC` is closed under formal integration `Series.integ`. -/
theorem isGPAC_integ {f : Series} (hf : IsGPAC f) : IsGPAC (Series.integ f) := by
  rcases hf with ⟨sys, W, v, hwf, hsol, hv, rfl⟩
  have hPwf : (PolyExpr.var v).WF (sys.length + 1) := by
    simp [PolyExpr.WF]; omega
  refine ⟨sys ++ [(0, .var v)], extendState sys.length W (Series.integ (W v)),
    sys.length, extendSys_wf hwf 0 (.var v) hPwf, ?_, by simp, by simp [extendState]⟩
  refine extendSys_solves hwf hsol rfl fun n ↦ ?_
  simp [PolyExpr.eval, extendState, hv, Series.deriv_integ]

/-- `IsGPAC` is closed under formal differentiation `Series.deriv`. -/
theorem isGPAC_deriv {f : Series} (hf : IsGPAC f) : IsGPAC (Series.deriv f) := by
  rcases hf with ⟨sys, W, v, hwf, hsol, hv, rfl⟩
  let P : PolyExpr := sys[v].2.derivSym sys
  have hPv : sys[v].2.WF sys.length := hwf sys[v] (List.getElem_mem hv)
  have hPwfS : P.WF sys.length := PolyExpr.derivSym_wf sys hwf hPv
  refine ⟨sys ++ [(Series.deriv (W v) 0, P)], extendState sys.length W (Series.deriv (W v)),
    sys.length, extendSys_wf hwf _ P (PolyExpr.wf_mono (Nat.le_succ _) hPwfS), ?_,
    by simp, by simp [extendState]⟩
  refine extendSys_solves hwf hsol rfl fun n ↦ ?_
  have hext : P.eval (extendState sys.length W (Series.deriv (W v))) = P.eval W :=
    PolyExpr.eval_congr (fun u hu ↦ by simp [extendState, hu]) P hPwfS
  rw [hext]
  have hd : Series.deriv (W v) = sys[v].2.eval W := funext (hsol v hv).2
  rw [hd]
  exact PolyExpr.eval_deriv sys hsol hPv n

/-! ## Closure under reciprocals -/

/-- `IsGPAC` is closed under reciprocals: if `IsGPAC f` and `f 0 ≠ 0`, there is a
GPAC-generable `h` with `Series.mul f h = Series.const 1`. -/
theorem isGPAC_inv {f : Series} (hf : IsGPAC f) (h0 : f 0 ≠ 0) :
    ∃ h : Series, IsGPAC h ∧ Series.mul f h = Series.const 1 := by
  rcases hf with ⟨sys, W, v, hwf, hsol, hv, rfl⟩
  let n := sys.length
  let P : PolyExpr := .sub (.const 0) (.mul sys[v].2 (.mul (.var n) (.var n)))
  let sysInv : PolySys := sys ++ [(1 / W v 0, P)]
  have hPv : sys[v].2.WF n := hwf sys[v] (List.getElem_mem hv)
  have hPwf : P.WF (n + 1) :=
    ⟨trivial, ⟨PolyExpr.wf_mono (Nat.le_succ _) hPv, ⟨Nat.lt_succ_self n, Nat.lt_succ_self n⟩⟩⟩
  have hwfInv : sysInv.WF := extendSys_wf hwf (1 / W v 0) P hPwf
  let S := PolySys.sol sysInv
  have hSsol : sysInv.Solves S := PolySys.sol_solves sysInv hwfInv
  -- S restricted to indices < n also solves sys, hence agrees with W on indices < n
  have hS_sys : sys.Solves S := by
    intro u hu
    have hu' : u < sysInv.length := by simp [sysInv]; omega
    have hget : sysInv[u]'hu' = sys[u] := by simp [sysInv, List.getElem_append_left hu]
    have hSu := hSsol u hu'
    rw [hget] at hSu
    exact hSu
  have hSW : ∀ u < n, S u = W u := PolySys.sol_unique sys hwf hS_sys hsol
  have hSv : S v = W v := hSW v hv
  let h := S n
  have hn_lt : n < sysInv.length := by simp [sysInv, n]
  have h_gpac : IsGPAC h := ⟨sysInv, S, n, hwfInv, hSsol, hn_lt, rfl⟩
  -- Prove r := 1 - f * h satisfies r 0 = 0 and r' = (-f' * h) * r
  have hget_n : sysInv[n]'hn_lt = (1 / W v 0, P) := by
    simp [sysInv, n, List.getElem_append_right (le_refl _)]
  have hSn := hSsol n hn_lt
  rw [hget_n] at hSn
  have hh0 : h 0 = 1 / W v 0 := hSn.1
  have hhd : ∀ k, Series.deriv h k =
      0 - Series.mul (Series.deriv (W v)) (Series.mul h h) k := by
    intro k
    have hk := hSn.2 k
    simp only [P, PolyExpr.eval, Series.sub] at hk
    have h0k : Series.const 0 k = 0 := by cases k <;> rfl
    have hPv_eq : sys[v].2.eval S = Series.deriv (W v) := by
      rw [PolyExpr.eval_congr hSW sys[v].2 hPv]
      exact (funext (hsol v hv).2).symm
    rw [h0k, hPv_eq] at hk
    exact hk
  let r := Series.sub (Series.const 1) (Series.mul (W v) h)
  have hr0 : r 0 = 0 := by
    change 1 - ∑ j ∈ Finset.range 1, W v j * h (0 - j) = 0
    rw [Finset.sum_range_one, Nat.sub_zero, hh0]
    field_simp
    ring
  have hrd : ∀ k, Series.deriv r k =
      Series.mul (Series.sub (Series.const 0) (Series.mul (Series.deriv (W v)) h)) r k := by
    intro k
    simp only [r]
    rw [Series.deriv_sub, Series.deriv_const, Series.deriv_mul]
    have hfh' : Series.mul (W v) (Series.deriv h) k =
        0 - Series.mul (W v) (Series.mul (Series.deriv (W v)) (Series.mul h h)) k := by
      have hsub : Series.deriv h =
          Series.sub (Series.const 0) (Series.mul (Series.deriv (W v)) (Series.mul h h)) := by
        funext m
        rw [hhd m, Series.sub_apply]
        cases m <;> simp [Series.const]
      rw [hsub, Series.mul_sub, Series.mul_zero]
    rw [hfh']
    have hA : Series.mul (Series.sub (Series.const 0) (Series.mul (Series.deriv (W v)) h))
        (Series.sub (Series.const 1) (Series.mul (W v) h)) k =
        (0 - Series.mul (Series.deriv (W v)) h k) -
        (0 - Series.mul (Series.mul (Series.deriv (W v)) h) (Series.mul (W v) h) k) := by
      rw [Series.mul_sub, Series.sub_mul, Series.sub_mul, Series.zero_mul, Series.zero_mul,
        Series.mul_one]
    rw [hA]
    have hassoc :
        Series.mul (W v) (Series.mul (Series.deriv (W v)) (Series.mul h h)) k =
        Series.mul (Series.mul (Series.deriv (W v)) h) (Series.mul (W v) h) k := by
      have hcomm1 : Series.mul (W v) (Series.deriv (W v)) = Series.mul (Series.deriv (W v)) (W v) :=
        funext (Series.mul_comm _ _)
      have hcomm2 : Series.mul h (Series.mul (W v) h) = Series.mul (W v) (Series.mul h h) := by
        have hch : Series.mul h (W v) = Series.mul (W v) h := funext (Series.mul_comm _ _)
        funext m
        rw [← Series.mul_assoc, hch, Series.mul_assoc]
      rw [← Series.mul_assoc, hcomm1, Series.mul_assoc, ← hcomm2, ← Series.mul_assoc]
    rw [hassoc]
    ring
  have hr_zero : r = Series.const 0 := Series.eq_zero_of_deriv_mul hr0 hrd
  refine ⟨h, h_gpac, ?_⟩
  funext k
  have hk := congrFun hr_zero k
  simp only [r, Series.sub] at hk
  have h0k : Series.const 0 k = 0 := by cases k <;> rfl
  rw [h0k] at hk
  linarith

/-! ## Closure under composition -/

/-- `IsGPAC` is closed under formal composition `Series.compZero` (`f ∘ (g - g(0))`). -/
theorem isGPAC_compZero {f g : Series} (hf : IsGPAC f) (hg : IsGPAC g) :
    IsGPAC (Series.compZero f g) := by
  rcases hf with ⟨sysF, WF, vF, hwfF, hsolF, hvF, rfl⟩
  rcases hg with ⟨sysG, WG, vG, hwfG, hsolG, hvG, rfl⟩
  let nG := sysG.length
  let G' : PolyExpr := sysG[vG].2
  let compSys : PolySys :=
    sysG ++ sysF.map (fun p ↦ (p.1, .mul G' (p.2.shiftVars nG)))
  let W : ℕ → Series :=
    fun u ↦ if u < nG then WG u else Series.compZero (WF (u - nG)) (WG vG)
  have hlen : compSys.length = nG + sysF.length := by simp [compSys, nG]
  have hwf : compSys.WF := by
    intro p hp
    rw [hlen]
    simp only [compSys, List.mem_append, List.mem_map] at hp
    rcases hp with hpG | ⟨q, hqF, rfl⟩
    · exact PolyExpr.wf_mono (Nat.le_add_right _ _) (hwfG p hpG)
    · refine ⟨PolyExpr.wf_mono (Nat.le_add_right _ _) (hwfG sysG[vG] (List.getElem_mem hvG)), ?_⟩
      have hs := PolyExpr.shiftVars_wf (offset := nG) (hwfF q hqF)
      exact PolyExpr.wf_mono (by omega) hs
  have hsol : compSys.Solves W := by
    intro u hu
    rw [hlen] at hu
    by_cases hlt : u < nG
    · have hget : compSys[u]'(by rw [hlen]; exact hu) = sysG[u] := by
        simp [compSys, List.getElem_append_left hlt]
      rw [hget]
      have hWu : W u = WG u := by simp [W, hlt]
      rw [hWu]
      refine ⟨(hsolG u hlt).1, fun n ↦ ?_⟩
      rw [(hsolG u hlt).2 n]
      have hev : sysG[u].2.eval WG = sysG[u].2.eval W :=
        PolyExpr.eval_congr (fun i hi ↦ by simp [W, nG, hi]) sysG[u].2
          (hwfG sysG[u] (List.getElem_mem hlt))
      rw [hev]
    · have huF : u - nG < sysF.length := by omega
      have hget : compSys[u]'(by rw [hlen]; exact hu) =
          (sysF[u - nG].1, .mul G' (sysF[u - nG].2.shiftVars nG)) := by
        simp [compSys, nG, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [hget]
      have hWu : W u = Series.compZero (WF (u - nG)) (WG vG) := by simp [W, hlt]
      rw [hWu]
      refine ⟨?_, fun n ↦ ?_⟩
      · rw [Series.compZero_zero, (hsolF (u - nG) huF).1]
      · rw [Series.compZero_deriv]
        simp only [PolyExpr.eval, PolyExpr.eval_shiftVars]
        have hG' : Series.deriv (WG vG) = G'.eval W := by
          have heq : G'.eval WG = G'.eval W :=
            PolyExpr.eval_congr (fun i hi ↦ by simp [W, nG, hi]) G'
              (hwfG sysG[vG] (List.getElem_mem hvG))
          rw [← heq]
          exact funext (hsolG vG hvG).2
        have hF' : Series.compZero (Series.deriv (WF (u - nG))) (WG vG) =
            sysF[u - nG].2.eval (fun i ↦ W (i + nG)) := by
          have hdF : Series.deriv (WF (u - nG)) = sysF[u - nG].2.eval WF :=
            funext (hsolF (u - nG) huF).2
          rw [hdF]
          funext m
          rw [PolyExpr.eval_compZero WF (WG vG) sysF[u - nG].2 m]
          exact congrFun
            (PolyExpr.eval_congr
              (fun i _ ↦ by simp [W, show ¬ (i + nG < nG) by omega])
              sysF[u - nG].2 (hwfF sysF[u - nG] (List.getElem_mem huF))) m
        rw [hG', hF']
  refine ⟨compSys, W, nG + vF, hwf, hsol, by rw [hlen]; omega, ?_⟩
  simp [W, show ¬ (nG + vF < nG) by omega]

end GPACClosure
