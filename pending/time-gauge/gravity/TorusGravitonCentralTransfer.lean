import TorusGravitonCentralPatch

/-! # Stability of the interference gap under small changes of both inputs -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


open Sample (ev ev_eq)
variable {x y u v : ℕ → Hilbert}

private theorem inner_close (A : End)
    (hx : ∀ᶠ n in atTop, ‖x n‖ ≤ 2) (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ 2)
    (hx' : Tendsto (fun n => ‖x n-u n‖) atTop (𝓝 0))
    (hy' : Tendsto (fun n => ‖y n-v n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪x n,A (y n)⟫_ℂ - ⟪u n,A (v n)⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Tendsto (fun n => 2 * (‖A‖ * ‖y n-v n‖) + ‖x n-u n‖ * (‖A‖ * 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_add] using
      ((hy'.const_mul ‖A‖).const_mul 2).add (hx'.mul_const (‖A‖ * 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hx,hv] with n h₁ h₂
  have he : ⟪x n,A (y n)⟫_ℂ - ⟪u n,A (v n)⟫_ℂ =
      ⟪x n,A (y n-v n)⟫_ℂ + ⟪x n-u n,A (v n)⟫_ℂ := by
    rw [map_sub,inner_sub_right,inner_sub_left]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((matrix_bound A _ _).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    ((matrix_bound A _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg A)) (norm_nonneg _))))

private theorem ev_close (A : End)
    (hx : ∀ᶠ n in atTop, ‖x n‖ ≤ 2) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ 2)
    (hx' : Tendsto (fun n => ‖x n-u n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ev (x n) A - ev (u n) A) atTop (𝓝 0) := by
  simpa only [Function.comp_def,ev_eq,Complex.sub_re,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp (inner_close A hx hu hx' hx')

private theorem superpose_formula (A : End) (x y : Hilbert) :
    ev (superpose x y) A = ev (x+y) A / ‖x+y‖^2 := by
  rw [superpose,scale_eval,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

private theorem pair_sum_sq (hx : Tendsto (fun n => ‖x n‖^2) atTop (𝓝 1))
    (hy : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 1))
    (ho : Tendsto (fun n => ⟪x n,y n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n+y n‖^2) atTop (𝓝 2) := by
  simp_rw [superpose_sq]
  have hv := (hx.add (((Complex.continuous_re.tendsto _).comp ho).const_mul 2)).add hy
  norm_num at hv
  exact hv

private theorem gap_close (A : End)
    (hx : ∀ᶠ n in atTop, ‖x n‖ ≤ 1) (hy : ∀ᶠ n in atTop, ‖y n‖ ≤ 1)
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ 1) (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ 1)
    (hx' : Tendsto (fun n => ‖x n-u n‖) atTop (𝓝 0))
    (hy' : Tendsto (fun n => ‖y n-v n‖) atTop (𝓝 0))
    (hs : Tendsto (fun n => ‖x n+y n‖^2) atTop (𝓝 2))
    (ht : Tendsto (fun n => ‖u n+v n‖^2) atTop (𝓝 2)) :
    Tendsto (fun n => testGap A (x n) (y n) - testGap A (u n) (v n)) atTop (𝓝 0) := by
  have h₁ : ∀ᶠ n in atTop, ‖x n+y n‖ ≤ 2 := by
    filter_upwards [hx,hy] with n hh hk
    exact (norm_add_le _ _).trans (by linarith only [hh,hk])
  have h₂ : ∀ᶠ n in atTop, ‖u n+v n‖ ≤ 2 := by
    filter_upwards [hu,hv] with n hh hk
    exact (norm_add_le _ _).trans (by linarith only [hh,hk])
  have h₃ : Tendsto (fun n => ‖x n+y n-(u n+v n)‖) atTop (𝓝 0) := by
    have he : Tendsto (fun n => ‖x n-u n‖+‖y n-v n‖) atTop (𝓝 0) := by
      simpa only [zero_add] using hx'.add hy'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  have h₄ : Tendsto (fun n => ((‖x n+y n‖^2)⁻¹ - (‖u n+v n‖^2)⁻¹) *
      ev (u n+v n) A) atTop (𝓝 0) := by
    have hi := (hs.inv₀ (by norm_num)).sub (ht.inv₀ (by norm_num))
    rw [sub_self] at hi
    apply hi.zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a:=2*(‖A‖*2))
    filter_upwards [h₂] with n h
    rw [Function.comp_apply,Real.norm_eq_abs,ev_eq]
    exact (Complex.abs_re_le_norm _).trans ((matrix_bound A _ _).trans
      (mul_le_mul h (mul_le_mul_of_nonneg_left h (norm_nonneg A)) (by positivity) (by norm_num)))
  have h₅ := (ev_close (x:=fun n => x n+y n) (u:=fun n => u n+v n) A h₁ h₂ h₃).div hs
    (by norm_num)
  have hx₀ := ev_close A (hx.mono fun _ h => h.trans (by norm_num))
    (hu.mono fun _ h => h.trans (by norm_num)) hx'
  have hy₀ := ev_close A (hy.mono fun _ h => h.trans (by norm_num))
    (hv.mono fun _ h => h.trans (by norm_num)) hy'
  have h := (h₅.add h₄).sub ((hx₀.add hy₀).div_const 2)
  simp only [zero_div,zero_add,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [testGap,Pi.div_apply,superpose_formula]
  ring

open Escape (project)

theorem fixed_on_shells {F : ℕ → Set AllOcc} (hd : ∀ n m, n ≠ m → Disjoint (F n) (F m))
    (hx : ∀ᶠ n in atTop, ‖x n‖ = 1) (hy : ∀ᶠ n in atTop, ‖y n‖ = 1)
    (ho : Tendsto (fun n => ⟪x n,y n⟫_ℂ) atTop (𝓝 0))
    (hx' : Tendsto (fun n => ‖x n-project (F n) (x n)‖) atTop (𝓝 0))
    (hy' : Tendsto (fun n => ‖y n-project (F n) (y n)‖) atTop (𝓝 0)) :
    ∃ P : End, IsSelfAdjoint P ∧ P * P = P ∧ ‖P‖ ≤ 1 ∧
      Tendsto (fun n => testGap P (x n) (y n)) atTop (𝓝 (1/2:ℝ)) := by
  let u (n : ℕ) := project (F n) (x n)
  let v (n : ℕ) := project (F n) (y n)
  have hu : ∀ᶠ n in atTop, ‖u n‖ ≤ 1 :=
    hx.mono fun _ h => (Escape.project_le _ _).trans_eq h
  have hv : ∀ᶠ n in atTop, ‖v n‖ ≤ 1 :=
    hy.mono fun _ h => (Escape.project_le _ _).trans_eq h
  have h₁ : Tendsto (fun n => ‖x n‖^2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hx.mono fun _ h => by simp [h])
  have h₂ : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hy.mono fun _ h => by simp [h])
  have h₃ : Tendsto (fun n => ‖u n‖^2) atTop (𝓝 1) := by
    have h := h₁.sub (hx'.pow 2)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
    simpa only [Escape.project_distance,sub_sub_cancel,u] using h
  have h₄ : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 1) := by
    have h := h₂.sub (hy'.pow 2)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
    simpa only [Escape.project_distance,sub_sub_cancel,v] using h
  have h₅ : Tendsto (fun n => ⟪u n,v n⟫_ℂ) atTop (𝓝 0) := by
    have h := inner_close (x:=x) (y:=y) (u:=u) (v:=v) 1
      (hx.mono fun _ h => h.le.trans (by norm_num))
      (hv.mono fun _ h => h.trans (by norm_num)) hx' hy'
    simpa only [ContinuousLinearMap.one_apply,sub_sub_cancel,sub_zero] using ho.sub h
  obtain ⟨P,hP,hi,hb,h⟩ := patch_interference hd u v (fun _ => Escape.project_idem _ _)
    (fun _ => Escape.project_idem _ _)
  have h₆ := pair_sum_sq h₃ h₄ h₅
  have h₇ : Tendsto (fun n => testGap P (u n) (v n)) atTop (𝓝 (1/2:ℝ)) :=
    (interference_limit h₃ h₄ h₅).congr'
      ((h₆.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))).mono fun n hn => (h n hn).symm)
  have h₈ := gap_close (x:=x) (y:=y) (u:=u) (v:=v) P (hx.mono fun _ h => h.le)
    (hy.mono fun _ h => h.le) hu hv hx' hy' (pair_sum_sq h₁ h₂ ho) h₆
  refine ⟨P,hP,hi,hb,?_⟩
  simpa only [sub_add_cancel,zero_add] using h₈.add h₇

#print axioms fixed_on_shells

end ADM.Quantum.Osgood.Pair.Central
