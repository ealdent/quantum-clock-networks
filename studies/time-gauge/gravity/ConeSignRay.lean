import ConeSignTail

/-! # Signed time is injective on the complex rays for real potentials -/
noncomputable section
namespace ADM.Cone.KG
set_option maxHeartbeats 900000

variable {g : ℝ → ℂ} {v s t κ B : ℝ} {U : ℝ × ℝ → ℝ} {z : ℂ}

/-- The front fixes the magnitude of the time. At opposite times
the imaginary component removes the remaining ambiguity. -/
theorem time_of_ray (hv : 0 < v) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0)
    (hg : ContDiff ℝ 2 g) (he : RightEdge g B) (hpos : Sign.Positive g)
    (hz : ∀ x, evolve v U κ g (s,x) = z * evolve v U κ g (t,x)) : s = t := by
  have edge (r : ℝ) : RightEdge (fun x => evolve v U κ g (r,x)) (B + |v*r|) :=
    evolution_rightEdge v hu hg he (Complex.I * (κ:ℂ) - 1/2) r
  have hne : z ≠ 0 := by
    intro h
    obtain ⟨x,_,hx⟩ := (edge s).approach _ (sub_lt_self _ zero_lt_one)
    exact hx ((hz x).trans (by rw [h, zero_mul]))
  have hsame : RightEdge (fun x => evolve v U κ g (s,x)) (B + |v*t|) := by
    rw [show (fun x => evolve v U κ g (s,x)) =
      (fun x => z * evolve v U κ g (t,x)) from funext hz]
    exact Volume.edge_mul hne (edge t)
  have h := add_left_cancel ((edge s).unique hsame)
  rw [abs_mul,abs_mul] at h
  rcases abs_eq_abs.mp (mul_left_cancel₀ (abs_ne_zero.mpr hv.ne') h) with e|e
  · exact e
  rcases lt_trichotomy s 0 with hn|h0|hp
  · have ht : 0 < t := by linarith
    apply False.elim
    apply evolve_no_ray hv hu hk hg he hpos ht z⁻¹
    intro x
    rw [← e, hz x, inv_mul_cancel_left₀ hne]
  · linarith
  · have ht : t = -s := by linarith
    exact False.elim (evolve_no_ray hv hu hk hg he hpos hp z (by rwa [← ht]))

theorem compact_time_of_ray (hv : 0 < v) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g)
    (hz : ∀ x, evolve v U κ g (s,x) = z * evolve v U κ g (t,x)) : s = t :=
  time_of_ray hv hu hk hg (RightEdge.of_compact sg hne) hpos hz

#print axioms time_of_ray
#print axioms compact_time_of_ray
end ADM.Cone.KG
