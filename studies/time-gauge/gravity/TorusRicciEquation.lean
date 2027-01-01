import TorusRicciLine
import TorusRicciCurvature

/-! # The reconstructed Lorentzian metric satisfies the spacetime Einstein equation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

variable {γ : ℝ → State} {t ε : ℝ}

theorem coefficients (h : Trajectory u d ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x y : Point) (i j k : Axis) :
    christoffel (components b γ) (dual b γ) i j k (t,y) =
      (data b γ x).G i j k (t,y) := by
  have hc := (on_path h b ht x).self_of_nhds
  have he : ∀ᶠ r in 𝓝 t, ∀ y i j, components b γ i j (r,y) =
      (data b γ x).metric i j (r,y) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono
      fun r hr => components_at (h.pure r hr) (h.inside r hr) b x
  have hi := dual_at (h.pure _ ht) (h.inside _ ht) b x
  exact (christoffel_eq he hi y i j k).trans (hc.connection y i j k)

theorem riemann (h : Trajectory u d ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x y : Point) (i j k l : Axis) :
    curvature (christoffel (components b γ) (dual b γ)) i j k l (t,y) =
      curvature (data b γ x).G i j k l (t,y) := by
  have he := (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono
    fun _ hr => coefficients h b hr x
  exact curvature_eq he y i j k l

/-- No assumed spacetime field equation. The hypotheses are the actual
trajectory and gauge of the torus atlas with unit log-scale rate. -/
theorem ricci_eq (h : Trajectory u d ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) (i j : Axis) :
    ric (components b γ) (dual b γ) i j (t,x) = (3*c^2/16) * components b γ i j (t,x) := by
  have hc := (on_path h b ht x).self_of_nhds
  rw [components_eq (h.pure t ht) (h.inside t ht) b x i j,← hc.contracted x i j]
  unfold ric contraction
  exact Finset.sum_congr rfl fun k _ => riemann h b ht x x k i k j

#print axioms coefficients
#print axioms riemann
#print axioms ricci_eq
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
