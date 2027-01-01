import GowdyGeometryBalance

/-!
# The constraint integrals give a unique potential on the positive half-plane

The choice of base time and of one real integration constant fixes γ.
Values at nonpositive times play no part in the uniqueness statement.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 720000

/-- The two constraint equations with actual first derivatives. -/
structure Potential (φ γ : Field) : Prop where
  t : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun u => γ (u,p.2)) (energy φ p) p.1
  x : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun y => γ (p.1,y)) (flux φ p) p.2

variable {s t : ℝ} {φ γ : Field}

theorem Reduced.potential (h : Reduced φ γ) (hγ : Regular γ) : Potential φ γ where
  t p hp := by rw [← (h p hp).2.1]; exact hγ.t p hp
  x p hp := by rw [← (h p hp).2.2]; exact hγ.x p hp

theorem Potential.reduced (h : Potential φ γ) (hw : Solves φ) : Reduced φ γ :=
  fun p hp => ⟨hw p hp, (h.t p hp).deriv, (h.x p hp).deriv⟩

theorem reconstruct_potential (hφ : Smooth2 φ) (hw : Solves φ) (hs : 0 < s) (c : ℝ) :
    Potential φ (reconstruct φ c s) where
  t p hp := by
    have h := time_cont hφ.energy_smooth.cont p.2
    exact ((intervalIntegral.integral_hasDerivAt_right
      (time_integrable hφ.energy_smooth.cont hs hp p.2)
      (h.stronglyMeasurableAtFilter isOpen_Ioi p.1 hp)
      (h.continuousAt (lt_mem_nhds hp))).const_add c).add_const
        (∫ y in 0..p.2, flux φ (s,y))
  x p hp := by
    have e : (fun y => reconstruct φ c s (p.1,y)) =
        fun y => c + (∫ u in s..p.1, energy φ (u,0)) + ∫ a in 0..y, flux φ (p.1,a) :=
      funext fun y => path_independent hφ hw hs hp c y
    rw [e]
    exact ((flux_continuous hφ.regular hp).integral_hasStrictDerivAt 0 p.2).hasDerivAt.const_add _

theorem Potential.time_difference (h : Potential φ γ) (hφ : Smooth2 φ)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ u in s..t, energy φ (u,x)) = γ (t,x) - γ (s,x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => γ (u,x))
    (fun u hu => h.t (u,x) (time_pos hs ht hu)) (time_integrable hφ.energy_smooth.cont hs ht x)

theorem Potential.space_difference (h : Potential φ γ) (hφ : Smooth2 φ)
    (ht : 0 < t) (a b : ℝ) : (∫ x in a..b, flux φ (t,x)) = γ (t,b) - γ (t,a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => γ (t,x))
    (fun x _ => h.x (t,x) ht) ((flux_continuous hφ.regular ht).intervalIntegrable _ _)

theorem Potential.eq_reconstruct (h : Potential φ γ) (hφ : Smooth2 φ)
    (hs : 0 < s) (p : ℝ × ℝ) (hp : 0 < p.1) :
    γ p = reconstruct φ (γ (s,0)) s p := by
  rw [reconstruct, h.time_difference hφ hs hp, h.space_difference hφ hs]
  simp only [Prod.mk.eta]
  ring

#print axioms Reduced.potential
#print axioms Potential.reduced
#print axioms reconstruct_potential
#print axioms Potential.time_difference
#print axioms Potential.space_difference
#print axioms Potential.eq_reconstruct

end ADM.Gowdy
