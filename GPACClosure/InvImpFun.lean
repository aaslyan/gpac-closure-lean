/-
Copyright (c) 2026 Ara Aslyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ara Aslyan
-/
module

public import GPACClosure.Closure
import Mathlib.Tactic

/-!
# Local inverse function theorem and local implicit function theorem in `IsGPAC`

* `isGPAC_invFun`: if `g ∈ IsGPAC`, `g 0 = 0`, and `g 1 ≠ 0` (`g'(0) ≠ 0`), then there exists
  `y ∈ IsGPAC` with `y 0 = 0` and `Series.compZero g y = Series.varX`.
* `isGPAC_impFun`: given well-formed polynomial ODE systems `sysX`, `sysY` with solutions
  `X, Z` and a polynomial `E(X, Z)` satisfying `E(X(0), Z(0)) = 0` and
  `(∂_y E)(X(0), Z(0)) ≠ 0`, there exists `y ∈ IsGPAC` with `y 0 = 0` and
  `impEval sysX.length X Z E y = Series.const 0`.
-/

@[expose] public section

namespace GPACClosure

/-! ## Local inverse function theorem (`isGPAC_invFun`) -/

/-- Polynomial ODE system for the local inverse `y` of component `v` of `sys`:
variables `0 .. n-1` track `W_w = Z_w ∘ y` (`W_w' = F_w(W) · u`),
variable `n` tracks `y` (`y(0) = 0`, `y' = u`),
and variable `n + 1` tracks `u = 1 / g'(y)` (`u(0) = 1 / g'(0)`, `u' = -u^3 · H(W)`). -/
def invFunSys (sys : PolySys) (v : ℕ) (hv : v < sys.length) (g1 : ℚ) : PolySys :=
  let n := sys.length
  let Dg : PolyExpr := sys[v].2
  let H : PolyExpr := Dg.derivSym sys
  let u : PolyExpr := .var (n + 1)
  sys.map (fun p ↦ (p.1, .mul p.2 u)) ++
    [(0, u), (1 / g1, .sub (.const 0) (.mul (.mul (.mul u u) u) H))]

theorem invFunSys_length (sys : PolySys) (v : ℕ) (hv : v < sys.length) (g1 : ℚ) :
    (invFunSys sys v hv g1).length = sys.length + 2 := by
  simp [invFunSys]

theorem invFunSys_wf (sys : PolySys) (hwf : sys.WF) (v : ℕ) (hv : v < sys.length) (g1 : ℚ) :
    (invFunSys sys v hv g1).WF := by
  intro p hp
  rw [invFunSys_length]
  simp only [invFunSys, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with ⟨q, hq, rfl⟩ | rfl | rfl
  · exact ⟨PolyExpr.wf_mono (by omega) (hwf q hq), by simp [PolyExpr.WF]⟩
  · simp [PolyExpr.WF]
  · have hDg : sys[v].2.WF sys.length := hwf sys[v] (List.getElem_mem hv)
    have hH : (sys[v].2.derivSym sys).WF sys.length := PolyExpr.derivSym_wf sys hwf hDg
    refine ⟨trivial, ⟨⟨⟨by simp [PolyExpr.WF], by simp [PolyExpr.WF]⟩, by simp [PolyExpr.WF]⟩,
      PolyExpr.wf_mono (by omega) hH⟩⟩

/-- **Local inverse function theorem in `IsGPAC`**:
if `g` is GPAC-generable with `g 0 = 0` and `g 1 ≠ 0` (`g'(0) ≠ 0`), then there exists
a GPAC-generable formal power series `y` with `y 0 = 0` and `g ∘ y = x`. -/
theorem isGPAC_invFun {g : Series} (hg : IsGPAC g) (h0 : g 0 = 0) (h1 : g 1 ≠ 0) :
    ∃ y : Series, IsGPAC y ∧ y 0 = 0 ∧ Series.compZero g y = Series.varX := by
  rcases hg with ⟨sys, Z, v, hwf, hsol, hv, rfl⟩
  let n := sys.length
  let Dg : PolyExpr := sys[v].2
  let H : PolyExpr := Dg.derivSym sys
  let sysI := invFunSys sys v hv (Z v 1)
  have hwfI : sysI.WF := invFunSys_wf sys hwf v hv (Z v 1)
  let S := PolySys.sol sysI
  have hSsol : sysI.Solves S := PolySys.sol_solves sysI hwfI
  have hlen : sysI.length = n + 2 := invFunSys_length sys v hv (Z v 1)
  let y : Series := S n
  let uS : Series := S (n + 1)
  have hn_lt : n < sysI.length := by omega
  have hn1_lt : n + 1 < sysI.length := by omega
  have hy_gpac : IsGPAC y := ⟨sysI, S, n, hwfI, hSsol, hn_lt, rfl⟩
  -- Read off equations for y, uS, and S w (w < n)
  have hget_y : sysI[n]'hn_lt = (0, .var (n + 1)) := by
    simp [sysI, invFunSys, n]
  have hget_u : sysI[n + 1]'hn1_lt =
      (1 / Z v 1, .sub (.const 0) (.mul (.mul (.mul (.var (n + 1)) (.var (n + 1))) (.var (n + 1))) H)) := by
    simp [sysI, invFunSys, n, H, Dg]
  have hy_eq := hSsol n hn_lt
  rw [hget_y] at hy_eq
  have hy0 : y 0 = 0 := hy_eq.1
  have hyd : ∀ k, Series.deriv y k = uS k := hy_eq.2
  have hu_eq := hSsol (n + 1) hn1_lt
  rw [hget_u] at hu_eq
  have hu0 : uS 0 = 1 / Z v 1 := hu_eq.1
  have hud : ∀ k, Series.deriv uS k =
      0 - Series.mul (Series.mul (Series.mul uS uS) uS) (H.eval S) k := by
    intro k
    have hk := hu_eq.2 k
    simp only [PolyExpr.eval, Series.sub] at hk
    have h0k : Series.const 0 k = 0 := by cases k <;> rfl
    rw [h0k] at hk
    exact hk
  have hSw_eq : ∀ w (hw : w < n),
      S w 0 = sys[w].1 ∧ ∀ k, Series.deriv (S w) k = Series.mul (sys[w].2.eval S) uS k := by
    intro w hw
    have hw' : w < sysI.length := by omega
    have hget_w : sysI[w]'hw' = (sys[w].1, .mul sys[w].2 (.var (n + 1))) := by
      have hw_map : w < (sys.map (fun p ↦ (p.1, PolyExpr.mul p.2 (.var (n + 1))))).length := by
        simpa [n] using hw
      simp [sysI, invFunSys, n, List.getElem_append_left hw_map]
    have hSw := hSsol w hw'
    rw [hget_w] at hSw
    exact hSw
  -- Step 1: S w = Series.compZero (Z w) y for all w < n
  have hSW_deg : ∀ m : ℕ, ∀ w < n, S w m = Series.compZero (Z w) y m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro w hw
      cases m with
      | zero =>
        rw [(hSw_eq w hw).1, Series.compZero_zero, (hsol w hw).1]
      | succ k =>
        have hPw : sys[w].2.WF n := hwf sys[w] (List.getElem_mem hw)
        have h1 : ((k + 1 : ℕ) : ℚ) * S w (k + 1) = Series.mul (sys[w].2.eval S) uS k :=
          (hSw_eq w hw).2 k
        have h2 : ((k + 1 : ℕ) : ℚ) * Series.compZero (Z w) y (k + 1) =
            Series.mul (sys[w].2.eval (fun i ↦ Series.compZero (Z i) y)) uS k := by
          change Series.deriv (Series.compZero (Z w) y) k = _
          rw [Series.compZero_deriv, Series.mul_comm]
          have hdZ : Series.deriv (Z w) = sys[w].2.eval Z := funext (hsol w hw).2
          have hdy : Series.deriv y = uS := funext hyd
          rw [hdZ, hdy]
          exact Series.mul_congr_le
            (fun j _ ↦ PolyExpr.eval_compZero Z y sys[w].2 j) (fun _ _ ↦ rfl)
        have hev : Series.mul (sys[w].2.eval S) uS k =
            Series.mul (sys[w].2.eval (fun i ↦ Series.compZero (Z i) y)) uS k :=
          Series.mul_congr_le
            (fun j hj ↦ PolyExpr.eval_congr_le
              (fun i hi r hr ↦ ih r (by omega) i hi) sys[w].2 hPw j le_rfl)
            (fun _ _ ↦ rfl)
        have hmul : ((k + 1 : ℕ) : ℚ) * S w (k + 1) =
            ((k + 1 : ℕ) : ℚ) * Series.compZero (Z w) y (k + 1) := by
          rw [h1, hev, ← h2]
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne hmul
  have hSW : ∀ w < n, S w = Series.compZero (Z w) y :=
    fun w hw ↦ funext fun m ↦ hSW_deg m w hw
  -- Step 2: (Dg.eval S) * uS = 1
  have hDg_wf : Dg.WF n := hwf sys[v] (List.getElem_mem hv)
  have hH_wf : H.WF n := PolyExpr.derivSym_wf sys hwf hDg_wf
  have hDg_comp : Dg.eval S = Series.compZero (Dg.eval Z) y := by
    funext m
    rw [PolyExpr.eval_congr hSW Dg hDg_wf, PolyExpr.eval_compZero Z y Dg m]
  have hH_comp : H.eval S = Series.compZero (H.eval Z) y := by
    funext m
    rw [PolyExpr.eval_congr hSW H hH_wf, PolyExpr.eval_compZero Z y H m]
  have hDg_deriv : ∀ k, Series.deriv (Dg.eval S) k = Series.mul uS (H.eval S) k := by
    intro k
    rw [hDg_comp, Series.compZero_deriv]
    have hdy : Series.deriv y = uS := funext hyd
    have hdDg : Series.deriv (Dg.eval Z) = H.eval Z := funext (PolyExpr.eval_deriv sys hsol hDg_wf)
    rw [hdy, hdDg, ← hH_comp]
  let r := Series.sub (Series.const 1) (Series.mul (Dg.eval S) uS)
  have hDg0 : Dg.eval S 0 = Z v 1 := by
    rw [hDg_comp, Series.compZero_zero, ← (hsol v hv).2 0]
    simp [Series.deriv]
  have hr0 : r 0 = 0 := by
    change 1 - ∑ j ∈ Finset.range 1, Dg.eval S j * uS (0 - j) = 0
    rw [Finset.sum_range_one, Nat.sub_zero, hDg0, hu0]
    field_simp
    ring
  have hrd : ∀ k, Series.deriv r k =
      Series.mul (Series.sub (Series.const 0) (Series.mul (Series.mul uS uS) (H.eval S))) r k := by
    intro k
    simp only [r]
    rw [Series.deriv_sub, Series.deriv_const, Series.deriv_mul]
    have hterm1 : Series.mul (Series.deriv (Dg.eval S)) uS k =
        Series.mul (Series.mul uS uS) (H.eval S) k := by
      have hd_eq : Series.deriv (Dg.eval S) = Series.mul uS (H.eval S) := funext hDg_deriv
      have hcHu : Series.mul (H.eval S) uS = Series.mul uS (H.eval S) := funext (Series.mul_comm _ _)
      rw [hd_eq, Series.mul_assoc, hcHu, ← Series.mul_assoc]
    have hterm2 : Series.mul (Dg.eval S) (Series.deriv uS) k =
        0 - Series.mul (Series.mul (Series.mul uS uS) (H.eval S)) (Series.mul (Dg.eval S) uS) k := by
      have hu_eq' : Series.deriv uS =
          Series.sub (Series.const 0) (Series.mul (Series.mul (Series.mul uS uS) uS) (H.eval S)) := by
        funext m
        rw [hud m, Series.sub_apply]
        cases m <;> simp [Series.const]
      rw [hu_eq', Series.mul_sub, Series.mul_zero]
      congr 1
      have hcuH : Series.mul uS (H.eval S) = Series.mul (H.eval S) uS := funext (Series.mul_comm _ _)
      have hcomm1 : Series.mul (Series.mul (Series.mul uS uS) uS) (H.eval S) =
          Series.mul (Series.mul (Series.mul uS uS) (H.eval S)) uS := by
        funext m
        rw [Series.mul_assoc (Series.mul uS uS) uS (H.eval S),
            hcuH,
            ← Series.mul_assoc (Series.mul uS uS) (H.eval S) uS]
      have hcuD : Series.mul uS (Dg.eval S) = Series.mul (Dg.eval S) uS := funext (Series.mul_comm _ _)
      rw [hcomm1, Series.mul_comm (Dg.eval S), Series.mul_assoc, hcuD]
    rw [hterm1, hterm2]
    have hA : Series.mul (Series.sub (Series.const 0) (Series.mul (Series.mul uS uS) (H.eval S)))
        (Series.sub (Series.const 1) (Series.mul (Dg.eval S) uS)) k =
        (0 - Series.mul (Series.mul uS uS) (H.eval S) k) -
        (0 - Series.mul (Series.mul (Series.mul uS uS) (H.eval S)) (Series.mul (Dg.eval S) uS) k) := by
      rw [Series.mul_sub, Series.sub_mul, Series.sub_mul, Series.zero_mul, Series.zero_mul,
        Series.mul_one]
    rw [hA]
    ring
  have hr_zero : r = Series.const 0 := Series.eq_zero_of_deriv_mul hr0 hrd
  have hmul_one : Series.mul (Dg.eval S) uS = Series.const 1 := by
    funext k
    have hk := congrFun hr_zero k
    simp only [r, Series.sub] at hk
    have h0k : Series.const 0 k = 0 := by cases k <;> rfl
    rw [h0k] at hk
    linarith
  -- Step 3: Series.compZero (Z v) y = Series.varX
  refine ⟨y, hy_gpac, hy0, ?_⟩
  rw [← hSW v hv]
  refine Series.eq_of_zero_of_deriv ?_ fun k ↦ ?_
  · rw [(hSw_eq v hv).1, ← (hsol v hv).1, h0]
    rfl
  · rw [(hSw_eq v hv).2 k, hmul_one, Series.deriv_varX]

/-! ## Local implicit function theorem (`isGPAC_impFun`) -/

/-- Symbolic partial derivative `∂_x E` of `E(X(x), Z(y))` along the `x`-system `sysX`:
variables `< sysX.length` differentiate via `sysX`, and variables `≥ sysX.length` differentiate to `0`. -/
def impEx (sysX : PolySys) : PolyExpr → PolyExpr
  | .var u =>
      if u < sysX.length then (sysX.getD u (0, .const 0)).2
      else .const 0
  | .const _ => .const 0
  | .add a b => .add (impEx sysX a) (impEx sysX b)
  | .sub a b => .sub (impEx sysX a) (impEx sysX b)
  | .mul a b => .add (.mul (impEx sysX a) b) (.mul a (impEx sysX b))

theorem impEx_wf (sysX : PolySys) (hwfX : sysX.WF) (nY : ℕ) :
    ∀ {E : PolyExpr}, E.WF (sysX.length + nY) → (impEx sysX E).WF (sysX.length + nY)
  | .var u, _ => by
    simp only [impEx]
    split_ifs with hu
    · rw [PolySys.getD_eq_getElem sysX hu]
      exact PolyExpr.wf_mono (Nat.le_add_right _ _) (hwfX sysX[u] (List.getElem_mem hu))
    · trivial
  | .const _, _ => trivial
  | .add _ _, h => ⟨impEx_wf sysX hwfX nY h.1, impEx_wf sysX hwfX nY h.2⟩
  | .sub _ _, h => ⟨impEx_wf sysX hwfX nY h.1, impEx_wf sysX hwfX nY h.2⟩
  | .mul _ _, h =>
    ⟨⟨impEx_wf sysX hwfX nY h.1, h.2⟩, ⟨h.1, impEx_wf sysX hwfX nY h.2⟩⟩

theorem impEy_wf (nX : ℕ) (sysY : PolySys) (hwfY : sysY.WF) :
    ∀ {E : PolyExpr}, E.WF (nX + sysY.length) → (impEy nX sysY E).WF (nX + sysY.length)
  | .var u, hu => by
    simp only [impEy]
    split_ifs with hlt
    · trivial
    · have huY : u - nX < sysY.length := by simp [PolyExpr.WF] at hu; omega
      rw [PolySys.getD_eq_getElem sysY huY]
      have hs := PolyExpr.shiftVars_wf (offset := nX) (hwfY sysY[u - nX] (List.getElem_mem huY))
      exact PolyExpr.wf_mono (by omega) hs
  | .const _, _ => trivial
  | .add _ _, h => ⟨impEy_wf nX sysY hwfY h.1, impEy_wf nX sysY hwfY h.2⟩
  | .sub _ _, h => ⟨impEy_wf nX sysY hwfY h.1, impEy_wf nX sysY hwfY h.2⟩
  | .mul _ _, h =>
    ⟨⟨impEy_wf nX sysY hwfY h.1, h.2⟩, ⟨h.1, impEy_wf nX sysY hwfY h.2⟩⟩

/-- Polynomial ODE system for the local implicit function `y(x)` solving `E(X(x), Z(y(x))) = 0`:
* `0 .. nX - 1`: `X_u` (from `sysX`);
* `nX .. nX + nY - 1`: `W_w = Z_w ∘ y` (`W_w' = G_w(W) · y'`);
* `nX + nY`: `y` (`y(0) = 0`, `y' = -E_x · u`);
* `nX + nY + 1`: `u = 1 / E_y` (`u(0) = 1 / E_y(0)`, `u' = -u^2 · (E_{yx} + E_{yy} · y')`). -/
def impFunSys (sysX sysY : PolySys) (E : PolyExpr) (ey0 : ℚ) : PolySys :=
  let nX := sysX.length
  let N := nX + sysY.length
  let Ex := impEx sysX E
  let Ey := impEy nX sysY E
  let u : PolyExpr := .var (N + 1)
  let yRhs : PolyExpr := .sub (.const 0) (.mul Ex u)
  let Ey_x := impEx sysX Ey
  let Ey_y := impEy nX sysY Ey
  let uRhs : PolyExpr := .sub (.const 0) (.mul (.mul u u) (.add Ey_x (.mul Ey_y yRhs)))
  sysX ++
    sysY.map (fun p ↦ (p.1, .mul (p.2.shiftVars nX) yRhs)) ++
    [(0, yRhs), (1 / ey0, uRhs)]

theorem impFunSys_length (sysX sysY : PolySys) (E : PolyExpr) (ey0 : ℚ) :
    (impFunSys sysX sysY E ey0).length = sysX.length + sysY.length + 2 := by
  simp [impFunSys]
  omega

theorem impFunSys_wf (sysX sysY : PolySys) (hwfX : sysX.WF) (hwfY : sysY.WF)
    (E : PolyExpr) (hE : E.WF (sysX.length + sysY.length)) (ey0 : ℚ) :
    (impFunSys sysX sysY E ey0).WF := by
  let nX := sysX.length
  let nY := sysY.length
  let N := nX + nY
  have hEx : (impEx sysX E).WF N := impEx_wf sysX hwfX nY hE
  have hEy : (impEy nX sysY E).WF N := impEy_wf nX sysY hwfY hE
  have hEyx : (impEx sysX (impEy nX sysY E)).WF N := impEx_wf sysX hwfX nY hEy
  have hEyy : (impEy nX sysY (impEy nX sysY E)).WF N := impEy_wf nX sysY hwfY hEy
  have hyRhs : (PolyExpr.sub (.const 0) (.mul (impEx sysX E) (.var (N + 1)))).WF (N + 2) :=
    ⟨trivial, ⟨PolyExpr.wf_mono (by omega) hEx, by simp [PolyExpr.WF]⟩⟩
  intro p hp
  rw [impFunSys_length]
  simp only [impFunSys, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with (hpX | ⟨q, hqY, rfl⟩) | rfl | rfl
  · exact PolyExpr.wf_mono (by omega) (hwfX p hpX)
  · have hs := PolyExpr.shiftVars_wf (offset := nX) (hwfY q hqY)
    exact ⟨PolyExpr.wf_mono (by omega) hs, hyRhs⟩
  · exact hyRhs
  · exact ⟨trivial, ⟨⟨by simp [PolyExpr.WF], by simp [PolyExpr.WF]⟩,
      ⟨PolyExpr.wf_mono (by omega) hEyx, ⟨PolyExpr.wf_mono (by omega) hEyy, hyRhs⟩⟩⟩⟩

/-- Chain-rule differentiation of any `F(X(x), Z(y(x)))` along a coupled state `S` where
variables `< nX` follow `sysX` and variables `nX .. nX + nY - 1` follow `sysY` scaled by `dy`. -/
private theorem imp_eval_deriv (sysX sysY : PolySys) (S : ℕ → Series) (dy : Series)
    (hX : ∀ (u : ℕ) (hu : u < sysX.length), ∀ k, Series.deriv (S u) k = sysX[u].2.eval S k)
    (hY : ∀ (w : ℕ) (hw : w < sysY.length), ∀ k,
      Series.deriv (S (sysX.length + w)) k =
        Series.mul ((sysY[w].2.shiftVars sysX.length).eval S) dy k) :
    ∀ {F : PolyExpr}, F.WF (sysX.length + sysY.length) → ∀ k,
      Series.deriv (F.eval S) k =
        (impEx sysX F).eval S k + Series.mul ((impEy sysX.length sysY F).eval S) dy k
  | .var u, hu, k => by
    simp only [PolyExpr.eval, impEx, impEy]
    by_cases hlt : u < sysX.length
    · simp only [hlt, ↓reduceIte, PolySys.getD_eq_getElem sysX hlt, PolyExpr.eval,
        Series.zero_mul, add_zero]
      exact hX u hlt k
    · simp only [hlt, ↓reduceIte]
      have huY : u - sysX.length < sysY.length := by simp [PolyExpr.WF] at hu; omega
      rw [PolySys.getD_eq_getElem sysY huY]
      have h0k : Series.const 0 k = 0 := by cases k <;> rfl
      simp only [PolyExpr.eval, h0k, zero_add]
      have hu_eq : sysX.length + (u - sysX.length) = u := by omega
      have hYw := hY (u - sysX.length) huY k
      rwa [hu_eq] at hYw
  | .const q, _, k => by
    simp only [PolyExpr.eval, impEx, impEy, Series.deriv_const, Series.zero_mul, add_zero]
    cases k <;> rfl
  | .add a b, h, k => by
    simp only [PolyExpr.eval, impEx, impEy, Series.add]
    rw [Series.deriv_add, Series.add_mul,
        imp_eval_deriv sysX sysY S dy hX hY h.1 k,
        imp_eval_deriv sysX sysY S dy hX hY h.2 k]
    ring
  | .sub a b, h, k => by
    simp only [PolyExpr.eval, impEx, impEy, Series.sub]
    rw [Series.deriv_sub, Series.sub_mul,
        imp_eval_deriv sysX sysY S dy hX hY h.1 k,
        imp_eval_deriv sysX sysY S dy hX hY h.2 k]
    ring
  | .mul a b, h, k => by
    simp only [PolyExpr.eval, impEx, impEy, Series.add]
    rw [Series.deriv_mul, Series.add_mul]
    have hda : Series.deriv (a.eval S) =
        Series.add ((impEx sysX a).eval S) (Series.mul ((impEy sysX.length sysY a).eval S) dy) :=
      funext (imp_eval_deriv sysX sysY S dy hX hY h.1)
    have hdb : Series.deriv (b.eval S) =
        Series.add ((impEx sysX b).eval S) (Series.mul ((impEy sysX.length sysY b).eval S) dy) :=
      funext (imp_eval_deriv sysX sysY S dy hX hY h.2)
    rw [hda, hdb, Series.add_mul, Series.mul_add]
    have hc1 : Series.mul (Series.mul ((impEy sysX.length sysY a).eval S) dy) (b.eval S) k =
        Series.mul (Series.mul ((impEy sysX.length sysY a).eval S) (b.eval S)) dy k := by
      have hcdy : Series.mul dy (b.eval S) = Series.mul (b.eval S) dy := funext (Series.mul_comm _ _)
      rw [Series.mul_assoc, hcdy, ← Series.mul_assoc]
    have hc2 : Series.mul (a.eval S) (Series.mul ((impEy sysX.length sysY b).eval S) dy) k =
        Series.mul (Series.mul (a.eval S) ((impEy sysX.length sysY b).eval S)) dy k := by
      rw [← Series.mul_assoc]
    rw [hc1, hc2]
    ring

/-- **Local implicit function theorem in `IsGPAC`**:
given well-formed polynomial ODE systems `sysX`, `sysY` with solutions `X, Z` and a
polynomial expression `E(X, Z)` satisfying `E(X(0), Z(0)) = 0` and
`(∂_y E)(X(0), Z(0)) ≠ 0`, there exists a GPAC-generable formal power series `y`
with `y 0 = 0` such that `E(X(x), Z(y(x))) = 0` identically. -/
theorem isGPAC_impFun (sysX sysY : PolySys) (hwfX : sysX.WF) (hwfY : sysY.WF)
    {X Z : ℕ → Series} (hsolX : sysX.Solves X) (hsolY : sysY.Solves Z)
    (E : PolyExpr) (hE : E.WF (sysX.length + sysY.length))
    (h0 : impEval sysX.length X Z E (Series.const 0) 0 = 0)
    (h1 : impEval sysX.length X Z (impEy sysX.length sysY E) (Series.const 0) 0 ≠ 0) :
    ∃ y : Series, IsGPAC y ∧ y 0 = 0 ∧
      impEval sysX.length X Z E y = Series.const 0 := by
  let nX := sysX.length
  let nY := sysY.length
  let N := nX + nY
  let Ex := impEx sysX E
  let Ey := impEy nX sysY E
  let Ey_x := impEx sysX Ey
  let Ey_y := impEy nX sysY Ey
  let ey0 : ℚ := impEval nX X Z Ey (Series.const 0) 0
  let sysI := impFunSys sysX sysY E ey0
  have hwfI : sysI.WF := impFunSys_wf sysX sysY hwfX hwfY E hE ey0
  let S := PolySys.sol sysI
  have hSsol : sysI.Solves S := PolySys.sol_solves sysI hwfI
  have hlen : sysI.length = N + 2 := impFunSys_length sysX sysY E ey0
  let y : Series := S N
  let uS : Series := S (N + 1)
  have hN_lt : N < sysI.length := by omega
  have hN1_lt : N + 1 < sysI.length := by omega
  have hy_gpac : IsGPAC y := ⟨sysI, S, N, hwfI, hSsol, hN_lt, rfl⟩
  let yRhs : PolyExpr := .sub (.const 0) (.mul Ex (.var (N + 1)))
  let uRhs : PolyExpr :=
    .sub (.const 0) (.mul (.mul (.var (N + 1)) (.var (N + 1))) (.add Ey_x (.mul Ey_y yRhs)))
  -- Helper index lemmas on sysI
  have hlen_xy : (sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs))).length = N := by
    simp [N, nX, nY]
  have hget_X : ∀ u (hu : u < nX), sysI[u]'(by omega) = sysX[u] := by
    intro u hu
    have h1' : u < (sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs))).length := by
      rw [hlen_xy]; omega
    simp only [sysI, impFunSys]
    rw [List.getElem_append_left h1', List.getElem_append_left hu]
  have hget_Y : ∀ w (hw : w < nY),
      sysI[nX + w]'(by omega) = (sysY[w].1, .mul (sysY[w].2.shiftVars nX) yRhs) := by
    intro w hw
    have h1' : nX + w < (sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs))).length := by
      rw [hlen_xy]; omega
    simp only [sysI, impFunSys]
    rw [List.getElem_append_left h1', List.getElem_append_right (Nat.le_add_right nX w)]
    simp [nX, yRhs, Ex]
  have hget_y : sysI[N]'hN_lt = (0, yRhs) := by
    have h1 := List.getElem_append_right
      (as := sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs)))
      (bs := [(0, yRhs), (1 / ey0, uRhs)]) (i := N) (by rw [hlen_xy]) (h₂ := by simp; omega)
    have hsub : N - (sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs))).length = 0 := by
      rw [hlen_xy]; omega
    exact h1.trans ((getElem_congr_idx hsub).trans rfl)
  have hget_u : sysI[N + 1]'hN1_lt = (1 / ey0, uRhs) := by
    have h1 := List.getElem_append_right
      (as := sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs)))
      (bs := [(0, yRhs), (1 / ey0, uRhs)]) (i := N + 1) (by rw [hlen_xy]; omega)
      (h₂ := by simp; omega)
    have hsub : N + 1 - (sysX ++ sysY.map (fun p ↦ (p.1, PolyExpr.mul (p.2.shiftVars nX) yRhs))).length = 1 := by
      rw [hlen_xy]; omega
    exact h1.trans ((getElem_congr_idx hsub).trans rfl)
  -- Equations for y, uS, X-part, and Y-part
  have hy_eq := hSsol N hN_lt
  rw [hget_y] at hy_eq
  have hy0 : y 0 = 0 := hy_eq.1
  have hyd : ∀ k, Series.deriv y k = yRhs.eval S k := hy_eq.2
  have hu_eq := hSsol (N + 1) hN1_lt
  rw [hget_u] at hu_eq
  have hu0 : uS 0 = 1 / ey0 := hu_eq.1
  have hud : ∀ k, Series.deriv uS k = uRhs.eval S k := hu_eq.2
  have hS_Xsol : sysX.Solves S := by
    intro u hu
    have hSu := hSsol u (by omega)
    rw [hget_X u hu] at hSu
    exact hSu
  -- Step 1a: S u = X u for u < nX
  have hSX : ∀ u < nX, S u = X u := PolySys.sol_unique sysX hwfX hS_Xsol hsolX
  -- Step 1b: S (nX + w) = Series.compZero (Z w) y for w < nY
  have hSY_eq : ∀ w (hw : w < nY),
      S (nX + w) 0 = sysY[w].1 ∧
      ∀ k, Series.deriv (S (nX + w)) k =
        Series.mul ((sysY[w].2.shiftVars nX).eval S) (yRhs.eval S) k := by
    intro w hw
    have hSw := hSsol (nX + w) (by omega)
    rw [hget_Y w hw] at hSw
    exact hSw
  have hSY_deg : ∀ m : ℕ, ∀ w < nY, S (nX + w) m = Series.compZero (Z w) y m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro w hw
      cases m with
      | zero =>
        rw [(hSY_eq w hw).1, Series.compZero_zero, (hsolY w hw).1]
      | succ k =>
        have hPw : sysY[w].2.WF nY := hwfY sysY[w] (List.getElem_mem hw)
        have h1 : ((k + 1 : ℕ) : ℚ) * S (nX + w) (k + 1) =
            Series.mul ((sysY[w].2.shiftVars nX).eval S) (yRhs.eval S) k :=
          (hSY_eq w hw).2 k
        have h2 : ((k + 1 : ℕ) : ℚ) * Series.compZero (Z w) y (k + 1) =
            Series.mul (sysY[w].2.eval (fun i ↦ Series.compZero (Z i) y)) (yRhs.eval S) k := by
          change Series.deriv (Series.compZero (Z w) y) k = _
          rw [Series.compZero_deriv, Series.mul_comm]
          have hdZ : Series.deriv (Z w) = sysY[w].2.eval Z := funext (hsolY w hw).2
          have hdy : Series.deriv y = yRhs.eval S := funext hyd
          rw [hdZ, hdy]
          exact Series.mul_congr_le
            (fun j _ ↦ PolyExpr.eval_compZero Z y sysY[w].2 j) (fun _ _ ↦ rfl)
        have hev : Series.mul ((sysY[w].2.shiftVars nX).eval S) (yRhs.eval S) k =
            Series.mul (sysY[w].2.eval (fun i ↦ Series.compZero (Z i) y)) (yRhs.eval S) k := by
          rw [PolyExpr.eval_shiftVars]
          exact Series.mul_congr_le
            (fun j hj ↦ PolyExpr.eval_congr_le
              (fun i hi r hr ↦ by
                have hcomm : i + nX = nX + i := Nat.add_comm i nX
                rw [hcomm]
                exact ih r (by omega) i hi)
              sysY[w].2 hPw j le_rfl)
            (fun _ _ ↦ rfl)
        have hmul : ((k + 1 : ℕ) : ℚ) * S (nX + w) (k + 1) =
            ((k + 1 : ℕ) : ℚ) * Series.compZero (Z w) y (k + 1) := by
          rw [h1, hev, ← h2]
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne hmul
  have hS_impEval : ∀ (F : PolyExpr), F.WF N → F.eval S = impEval nX X Z F y := by
    intro F hF
    refine PolyExpr.eval_congr (fun u hu ↦ ?_) F hF
    by_cases hlt : u < nX
    · simp [hlt, hSX u hlt]
    · simp only [hlt, ↓reduceIte]
      have huY : u - nX < nY := by omega
      have hu_eq : nX + (u - nX) = u := by omega
      have h := funext fun m ↦ hSY_deg m (u - nX) huY
      rwa [hu_eq] at h
  have hS_zero : ∀ (F : PolyExpr), F.WF N →
      F.eval S 0 = impEval nX X Z F (Series.const 0) 0 := by
    intro F hF
    rw [hS_impEval F hF]
    refine PolyExpr.eval_congr_le (fun u _ m hm ↦ ?_) F hF 0 le_rfl
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    by_cases hlt : u < nX
    · simp [hlt]
    · simp [hlt, Series.compZero_zero]
  -- Step 2: Ey.eval S * uS = 1
  have hEy_wf : Ey.WF N := impEy_wf nX sysY hwfY hE
  have hEy_deriv : ∀ k, Series.deriv (Ey.eval S) k =
      Ey_x.eval S k + Series.mul (Ey_y.eval S) (yRhs.eval S) k :=
    imp_eval_deriv sysX sysY S (yRhs.eval S)
      (fun u hu k ↦ (hS_Xsol u hu).2 k)
      (fun w hw k ↦ (hSY_eq w hw).2 k) hEy_wf
  let dEy : Series := Series.add (Ey_x.eval S) (Series.mul (Ey_y.eval S) (yRhs.eval S))
  have hdEy_eq : Series.deriv (Ey.eval S) = dEy := funext hEy_deriv
  let r := Series.sub (Series.const 1) (Series.mul (Ey.eval S) uS)
  have hEy0 : Ey.eval S 0 = ey0 := hS_zero Ey hEy_wf
  have hr0 : r 0 = 0 := by
    change 1 - ∑ j ∈ Finset.range 1, Ey.eval S j * uS (0 - j) = 0
    rw [Finset.sum_range_one, Nat.sub_zero, hEy0, hu0]
    have hey0 : ey0 ≠ 0 := h1
    field_simp
    ring
  have hrd : ∀ k, Series.deriv r k =
      Series.mul (Series.sub (Series.const 0) (Series.mul dEy uS)) r k := by
    intro k
    simp only [r]
    rw [Series.deriv_sub, Series.deriv_const, Series.deriv_mul, hdEy_eq]
    have hu_eq' : Series.deriv uS =
        Series.sub (Series.const 0) (Series.mul (Series.mul uS uS) dEy) := by
      funext m
      rw [hud m]
      rfl
    rw [hu_eq', Series.mul_sub, Series.mul_zero]
    have hA : Series.mul (Series.sub (Series.const 0) (Series.mul dEy uS))
        (Series.sub (Series.const 1) (Series.mul (Ey.eval S) uS)) k =
        (0 - Series.mul dEy uS k) -
        (0 - Series.mul (Series.mul dEy uS) (Series.mul (Ey.eval S) uS) k) := by
      rw [Series.mul_sub, Series.sub_mul, Series.sub_mul, Series.zero_mul, Series.zero_mul,
        Series.mul_one]
    rw [hA]
    have hassoc : Series.mul (Ey.eval S) (Series.mul (Series.mul uS uS) dEy) k =
        Series.mul (Series.mul dEy uS) (Series.mul (Ey.eval S) uS) k := by
      have hc : Series.mul (Series.mul uS uS) dEy = Series.mul (Series.mul dEy uS) uS := by
        funext m
        rw [Series.mul_comm (Series.mul uS uS) dEy, ← Series.mul_assoc]
      have hcuE : Series.mul uS (Ey.eval S) = Series.mul (Ey.eval S) uS := funext (Series.mul_comm _ _)
      rw [hc, Series.mul_comm (Ey.eval S), Series.mul_assoc, hcuE]
    rw [hassoc]
    ring
  have hr_zero : r = Series.const 0 := Series.eq_zero_of_deriv_mul hr0 hrd
  have hEy_u : Series.mul (Ey.eval S) uS = Series.const 1 := by
    funext k
    have hk := congrFun hr_zero k
    simp only [r, Series.sub] at hk
    have h0k : Series.const 0 k = 0 := by cases k <;> rfl
    rw [h0k] at hk
    linarith
  -- Step 3: E.eval S = Series.const 0
  refine ⟨y, hy_gpac, hy0, ?_⟩
  rw [← hS_impEval E hE]
  refine Series.eq_of_zero_of_deriv ?_ fun k ↦ ?_
  · rw [hS_zero E hE, h0]
    rfl
  · rw [imp_eval_deriv sysX sysY S (yRhs.eval S)
        (fun u hu m ↦ (hS_Xsol u hu).2 m)
        (fun w hw m ↦ (hSY_eq w hw).2 m) hE k,
      Series.deriv_const]
    have hyRhs_eq : yRhs.eval S = Series.sub (Series.const 0) (Series.mul (Ex.eval S) uS) := rfl
    rw [hyRhs_eq, Series.mul_sub, Series.mul_zero]
    have hassoc : Series.mul (Ey.eval S) (Series.mul (Ex.eval S) uS) k = Ex.eval S k := by
      have hcEyEx : Series.mul (Ey.eval S) (Ex.eval S) = Series.mul (Ex.eval S) (Ey.eval S) :=
        funext (Series.mul_comm _ _)
      rw [← Series.mul_assoc, hcEyEx, Series.mul_assoc, hEy_u, Series.mul_one]
    rw [hassoc]
    ring

end GPACClosure
