import SliceLorentzFrame

/-! # Tangential and normal decomposition in a spacelike 3+1 frame -/
noncomputable section
namespace ADM.Slice.Lorentz
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- V is exactly one real parameter and three spatial parameters. -/
def adapted (z : Jet) (n : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight n +
    z.2.comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem adapted_apply (z : Jet) (n a : V) : adapted z n a = a.1 • n + z.2 a.2 := rfl

variable {g : Metric} {z : Jet} {n : V}

theorem normal_component (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (a : V) : g z.1 n (adapted z n a) = -a.1 := by
  rw [adapted_apply,map_add,map_smul,hu,hn,smul_eq_mul]
  ring

theorem adapted_bijective (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0) :
    Function.Bijective (adapted z n) := by
  have hi : Function.Injective (adapted z n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have he := normal_component hu hn a
    rw [ha,map_zero] at he
    have h0 : a.1 = 0 := neg_eq_zero.mp he.symm
    rw [adapted_apply,h0,zero_smul,zero_add] at ha
    exact Prod.ext h0 (spacelike_injective hq (ha.trans (map_zero z.2).symm))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (adapted z n).toLinearMap) rfl).mp hi⟩

/-- The normal frame really has Lorentz signature, via an explicit linear
    isomorphism and the positive spatial form. -/
theorem adapted_metric (hs : ∀ v w : V, g z.1 v w = g z.1 w v)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (a b : V) :
    g z.1 (adapted z n a) (adapted z n b) = -(a.1 * b.1) + induced g z a.2 b.2 := by
  rw [adapted_apply,adapted_apply,induced_apply]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hu,hn,hs (z.2 a.2) n]
  ring

theorem adapted_parallel (hq : Spacelike g z) (hn : ∀ x, g z.1 n (z.2 x) = 0) (a : V) :
    parallel g z (adapted z n a) = a.2 := by
  apply (up_eq hq _ _).mpr
  intro x
  rw [ContinuousLinearMap.comp_apply,adapted_apply,map_add,ContinuousLinearMap.add_apply,
    map_smul,ContinuousLinearMap.smul_apply,hn,smul_zero,zero_add]

/-- Orthogonal projection is intrinsic. The supplied unit normal is used
    only to certify the result at this jet. -/
theorem residual_eq (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0) (v : V) :
    residual g z v = (-g z.1 n v) • n := by
  obtain ⟨a,rfl⟩ := (adapted_bijective hq hu hn).surjective v
  rw [residual,adapted_parallel hq hn,normal_component hu hn,neg_neg,adapted_apply,
    add_sub_cancel_right]

theorem length_eq (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0) (T : V → V) :
    lengthSq g T z = (-g z.1 n (T z.1))^2 := by
  rw [lengthSq,residual_eq hq hu hn,map_smul,map_smul,ContinuousLinearMap.smul_apply,hu,
      smul_eq_mul,smul_eq_mul]
  ring

theorem normal_eq {T : V → V} (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (ht : g z.1 n (T z.1) < 0) : normal g T z = n := by
  rw [normal,length_eq hq hu hn,Real.sqrt_sq (neg_nonneg.mpr ht.le),residual_eq hq hu hn,
    inv_smul_smul₀ (neg_pos.mpr ht).ne']

#print axioms adapted_bijective
#print axioms adapted_metric
#print axioms normal_eq

end ADM.Slice.Lorentz
