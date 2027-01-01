import TorusQuadraticActionLimit

/-! # Exact action on the two traveling ladders of an active wave -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Action

theorem active_pair (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : regular x) (hy : regular y) :
    ⟪propagate s c A 0 t x,fullAnnihilate (.inr (i,b)) (propagate s c A 0 t y)⟫_ℂ =
      conj (waveDen (gain s c i) t)/2 * ⟪x,fullAnnihilate (.inr (i,b)) y⟫_ℂ +
        waveNum (gain s c i) t/2 * ⟪x,fullCreate (.inr (i,!b)) y⟫_ℂ := by
  have hk : gain s c i ≠ 0 := by
    have hi' : 0 < siteFreq i := TensorForm.K_pos _
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne') hi'.ne'
  obtain ⟨C,hC,h⟩ := Heisenberg.weighted |t| hi hk
  obtain ⟨D,hD⟩ := hy
  have h1 := annihilation_strong (.inr (i,b)) (tendsto_const_nhds (x:=y)) hD
  have h2 := creation_strong (.inr (i,!b)) (tendsto_const_nhds (x:=y)) hD
  have hg : Tendsto (fun N => Heisenberg.prediction s c i b N x y t) atTop
      (𝓝 (conj (waveDen (gain s c i) t)/2 * ⟪x,fullAnnihilate (.inr (i,b)) y⟫_ℂ +
        waveNum (gain s c i) t/2 * ⟪x,fullCreate (.inr (i,!b)) y⟫_ℂ)) :=
    ((tendsto_const_nhds.inner h1).const_mul _).add ((tendsto_const_nhds.inner h2).const_mul _)
  exact from_estimate (lower_tendsto s c A (.inr (i,b)) 0 t x ⟨D,hD⟩) hg hx ⟨D,hD⟩
    (mul_nonneg hC.le (abs_nonneg t)) (fun N hN => h N hN b x y t le_rfl)

end Action

/-- No total-particle cutoff remains on either side. The right hand side
uses the annihilator and the creator of the opposite traveling mode. -/
theorem propagate_annihilate (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : regular x) :
    fullAnnihilate (.inr (i,b)) (propagate s c A 0 t x) =
      propagate s c A 0 t ((conj (waveDen (gain s c i) t)/2) • fullAnnihilate (.inr (i,b)) x +
        (waveNum (gain s c i) t/2) • fullCreate (.inr (i,!b)) x) := by
  refine Action.ext _ fun y hy => ?_
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  exact Action.active_pair s hc hi b t hy hx

/-- Conjugate row of the canonical transformation, indexed by the sign
of the creator on the left. -/
theorem propagate_create (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : regular x) :
    fullCreate (.inr (i,b)) (propagate s c A 0 t x) =
      propagate s c A 0 t ((waveDen (gain s c i) t/2) • fullCreate (.inr (i,b)) x +
        (conj (waveNum (gain s c i) t)/2) • fullAnnihilate (.inr (i,!b)) x) := by
  refine Action.ext _ fun y hy => ?_
  rw [fullCreate_pair _ (propagate_preserves_regular _ _ _ _ _ hy)
    (propagate_preserves_regular _ _ _ _ _ hx),Action.active_pair s hc hi b t hx hy,
    inner_add_right,inner_smul_right,inner_smul_right,fullCreate_pair _ hy hx,
    fullCreate_pair _ hx hy]
  simp only [map_add,map_mul,map_div₀,map_ofNat,starRingEnd_self_apply]

#print axioms Action.active_pair
#print axioms propagate_annihilate
#print axioms propagate_create

end ADM.Quantum.Osgood.Quadratic
