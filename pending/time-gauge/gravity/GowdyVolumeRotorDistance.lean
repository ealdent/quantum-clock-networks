import GowdyVolumeRotorGap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance to all single products

The reference set includes unnormalized vectors, so its distance is
also a lower bound on distance to unit product vectors. No compactness
or existence of a nearest vector is required.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def separation (X : Kin E) : ℝ := Metric.infDist X {Y | Product Y}

theorem separation_le (X : Kin E) {Y : Kin E} (hY : Product Y) :
    separation X ≤ ‖X - Y‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (s := {Y | Product Y}) hY

theorem le_separation (X : Kin E) {d : ℝ} (h : ∀ Y : Kin E, Product Y → d ≤ ‖X - Y‖) :
    d ≤ separation X := by
  apply (Metric.le_infDist (s := {Y : Kin E | Product Y})
    ⟨tensor 0 0,tensor_product _ _⟩).mpr
  exact fun Y hY => by rw [dist_eq_norm]; exact h Y hY

theorem separation_filter {X Z : Kin E}
    (h : ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Z k = z • X k) :
    separation Z ≤ separation X := by
  apply le_separation
  intro Y hY
  obtain ⟨W,hW,_,he⟩ := product_filter hY h
  exact (separation_le Z hW).trans he

theorem separation_phase {X Z : Kin E}
    (h : ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ = 1 ∧ Z k = z • X k) :
    separation Z = separation X := by
  apply le_antisymm <;> apply separation_filter <;> filter_upwards [h] with k hk
  · obtain ⟨z,hn,hz⟩ := hk
    exact ⟨z,hn.le,hz⟩
  · obtain ⟨z,hn,hz⟩ := hk
    have hn' : z ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    exact ⟨z⁻¹,by rw [norm_inv,hn,inv_one],by rw [hz,inv_smul_smul₀ hn']⟩

private theorem coefficient_bound (v X Z : E) (h : ⟪v,Z⟫_ℂ = 0) :
    ‖⟪v,X⟫_ℂ‖ ≤ ‖v‖ * ‖X-Z‖ := by
  simpa only [inner_sub_right,h,sub_zero] using (norm_inner_le_norm (𝕜 := ℂ) v (X-Z))

private theorem pair_estimate (p q X Y Z : E) {D : ℝ} (hq : ⟪q,Z⟫_ℂ = 0)
    (hp : ‖⟪p,Y⟫_ℂ‖ ≤ ‖p‖ * D) (hd : 0 ≤ D) :
    ‖⟪p,X⟫_ℂ * ⟪q,X⟫_ℂ - ⟪p,Y⟫_ℂ * ⟪q,Y⟫_ℂ‖ ≤
      ‖p‖ * ‖q‖ * (‖X-Z‖ + D) * ‖X-Y‖ := by
  have he : ⟪p,X⟫_ℂ * ⟪q,X⟫_ℂ - ⟪p,Y⟫_ℂ * ⟪q,Y⟫_ℂ =
      ⟪p,X-Y⟫_ℂ * ⟪q,X⟫_ℂ + ⟪p,Y⟫_ℂ * ⟪q,X-Y⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add
      (mul_le_mul (norm_inner_le_norm p (X-Y)) (coefficient_bound q X Z hq)
        (norm_nonneg _) (by positivity))
      (mul_le_mul hp (norm_inner_le_norm q (X-Y)) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

def minorFactor (f g : Weyl.H) (x y : E) (X : Kin E) :=
  (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) * (‖tensor f x‖ + 6 * ‖X - tensor f x‖)

variable {f g : Weyl.H} {x y : E}

private theorem minor_near (hg : ⟪g,f⟫_ℂ = 0) (hy : ⟪y,x⟫_ℂ = 0)
    {X Y : Kin E} (hY : Product Y) (hn : ‖X-Y‖ ≤ ‖X - tensor f x‖) :
    ‖minor f g x y X‖ ≤ minorFactor f g x y X * ‖X - Y‖ := by
  let Z := tensor f x
  have h₀ : ‖Y-Z‖ ≤ 2 * ‖X-Z‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub Y X Z
    rw [norm_sub_rev Y X] at ht
    exact ht.trans ((add_le_add hn le_rfl).trans_eq (two_mul _).symm)
  have h₁ : ‖Y‖ ≤ ‖Z‖ + 2 * ‖X-Z‖ := by
    have ht := norm_add_le Z (Y-Z)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add le_rfl h₀)
  have ha := pair_estimate (tensor f x) (tensor g y) X Y Z
    (by rw [tensor_inner,hg,zero_mul]) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) (by positivity)
  have hb := pair_estimate (tensor f y) (tensor g x) X Y Z
    (by rw [tensor_inner,hg,zero_mul])
    ((coefficient_bound (tensor f y) Y Z (by rw [tensor_inner,hy,mul_zero])).trans
      (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))) (by positivity)
  rw [← sub_zero (minor f g x y X),← hY.minor_zero f g x y]
  unfold minor
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  simp only [minorFactor,Z,tensor_norm]
  ring

theorem minor_separation (hg : ⟪g,f⟫_ℂ = 0) (hy : ⟪y,x⟫_ℂ = 0) (X : Kin E) :
    ‖minor f g x y X‖ / minorFactor f g x y X ≤ separation X := by
  apply le_separation
  intro Y hY
  have hp : 0 ≤ minorFactor f g x y X := by unfold minorFactor; positivity
  rcases hp.eq_or_lt with h | h
  · rw [← h,div_zero]; exact norm_nonneg _
  apply (div_le_iff₀ h).mpr
  rw [mul_comm]
  rcases le_total ‖X-Y‖ ‖X - tensor f x‖ with hn|hn
  · exact minor_near hg hy hY hn
  · exact (minor_near hg hy (tensor_product f x) le_rfl).trans
      (mul_le_mul_of_nonneg_left hn hp)


#print axioms separation
#print axioms separation_le
#print axioms le_separation
#print axioms separation_filter
#print axioms separation_phase
#print axioms minorFactor
#print axioms minor_separation
end ADM.Gowdy.VolumeRotor
