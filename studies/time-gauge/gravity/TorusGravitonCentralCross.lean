import TorusGravitonCentralNorm

/-! # Off-diagonal bounds without a uniform norm bound on the meter

The testing operators are bounded. The separating self-adjoint operators
can grow arbitrarily fast, provided that they eventually commute with each
local test. The extension to the closure uses continuity of matrix elements.
-/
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


theorem matrix_bound (A : End) (x y : Hilbert) :
    ‖⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * (‖A‖ * ‖y‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _))

theorem matrix_unit (A : End) {x y : Hilbert} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,A y⟫_ℂ‖ ≤ ‖A‖ := by
  simpa only [hx,hy,one_mul,mul_one] using matrix_bound A x y

theorem cross_bound {D : End} (hD : IsSelfAdjoint D) (hc : Commute D A)
    {x y : Hilbert} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a b : ℝ) :
    |a-b| * ‖⟪x,A y⟫_ℂ‖ ≤ ‖A‖ *
      (‖D x - (a:ℂ) • x‖ + ‖D y - (b:ℂ) • y‖) := by
  have h : ⟪D x,A y⟫_ℂ = ⟪x,D (A y)⟫_ℂ := hD.isSymmetric _ _
  have e : D (A y) = A (D y) := DFunLike.congr_fun hc.eq y
  have he : ((a-b:ℝ):ℂ) * ⟪x,A y⟫_ℂ =
      ⟪x,A (D y - (b:ℂ) • y)⟫_ℂ - ⟪D x - (a:ℂ) • x,A y⟫_ℂ := by
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,inner_smul_left,
      Complex.conj_ofReal,Complex.ofReal_sub,h,e]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  refine (norm_sub_le _ _).trans ((add_le_add (matrix_bound A x _)
    (matrix_bound A _ y)).trans_eq ?_)
  rw [hx,hy]
  ring

variable {ι : Type} {l : Filter ι} {D O : ι → End} {x y : ι → Hilbert}
  {a b : ι → ℝ} {M δ : ℝ}

/-- A moving family of tests is allowed when it commutes exactly in the tail. -/
theorem moving_off (hD : ∀ j, IsSelfAdjoint (D j))
    (hc : ∀ᶠ j in l, Commute (D j) (O j)) (hM : ∀ᶠ j in l, ‖O j‖ ≤ M)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1)
    (hd : 0 < δ) (hg : ∀ᶠ j in l, δ ≤ |a j - b j|)
    (hr : Tendsto (fun j => ‖D j (x j) - (a j:ℂ) • x j‖) l (𝓝 0))
    (hs : Tendsto (fun j => ‖D j (y j) - (b j:ℂ) • y j‖) l (𝓝 0)) :
    Tendsto (fun j => ⟪x j,O j (y j)⟫_ℂ) l (𝓝 0) := by
  have ht : Tendsto (fun j => M *
      (‖D j (x j) - (a j:ℂ) • x j‖ + ‖D j (y j) - (b j:ℂ) • y j‖)) l (𝓝 0) := by
    simpa only [zero_add,mul_zero] using (hr.add hs).const_mul M
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hc,hM,hx,hy,hg,ht.eventually (gt_mem_nhds (mul_pos hd he))]
    with j hc' hm hx' hy' hg' hε
  rw [dist_zero_right]
  apply (mul_lt_mul_iff_right₀ hd).mp
  exact ((mul_le_mul_of_nonneg_right hg' (norm_nonneg _)).trans
    ((cross_bound (hD j) hc' hx' hy' (a j) (b j)).trans
      (mul_le_mul_of_nonneg_right hm (add_nonneg (norm_nonneg _) (norm_nonneg _))))).trans_lt hε

/-- Pass to operator-norm limits only after testing the two unit vectors. -/
theorem close_off (ha : QuasiLocal A)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1)
    (hoff : ∀ B, Local B → Tendsto (fun j => ⟪x j,B (y j)⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun j => ⟪x j,A (y j)⟫_ℂ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨B,hb,hAB⟩ := ha.approx (half_pos he)
  filter_upwards [hx,hy,Metric.tendsto_nhds.mp (hoff B hb) _ (half_pos he)]
    with j hx' hy' ht
  rw [dist_zero_right] at ht ⊢
  have h := matrix_unit (A-B) hx' hy'
  rw [ContinuousLinearMap.sub_apply,inner_sub_right] at h
  exact (norm_le_norm_sub_add _ ⟪x j,B (y j)⟫_ℂ).trans_lt (by linarith only [h,hAB,ht])

theorem off (ha : QuasiLocal A) (hD : ∀ j, IsSelfAdjoint (D j))
    (hc : ∀ B, Local B → ∀ᶠ j in l, Commute (D j) B)
    (hx : ∀ᶠ j in l, ‖x j‖ = 1) (hy : ∀ᶠ j in l, ‖y j‖ = 1)
    (hd : 0 < δ) (hg : ∀ᶠ j in l, δ ≤ |a j - b j|)
    (hr : Tendsto (fun j => ‖D j (x j) - (a j:ℂ) • x j‖) l (𝓝 0))
    (hs : Tendsto (fun j => ‖D j (y j) - (b j:ℂ) • y j‖) l (𝓝 0)) :
    Tendsto (fun j => ⟪x j,A (y j)⟫_ℂ) l (𝓝 0) := by
  apply close_off ha hx hy
  intro B hb
  exact moving_off (O:=fun _ => B) hD (hc B hb)
    (Eventually.of_forall fun _ => le_rfl) hx hy hd hg hr hs

#print axioms cross_bound
#print axioms moving_off
#print axioms close_off
#print axioms off

end ADM.Quantum.Osgood.Pair.Central
