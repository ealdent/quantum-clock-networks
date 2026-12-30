import TorusRicciShear
import TorusRicciGauss

/-! # The local clock solution is not a de Sitter coordinate patch -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

variable {γ : ℝ → State} {t ε p : ℝ} {j : Fin 5}

/-- The difference from the space-form Riemann tensor on four spatial
indices. On an Einstein solution the coefficient is Λ/3 = c²/16. -/
def tidal (b : Gauge u) (γ : ℝ → State) (x : Event) (i j k l : I) :=
  curvature (christoffel (components b γ) (dual b γ))
    (some i) (some j) (some k) (some l) x -
      c^2/16 * ((1:M) i k * components b γ (some j) (some l) x -
        (1:M) i l * components b γ (some j) (some k) x)

/-- At every event at least one spatial component differs from constant
curvature. This uses the positive speed of the metric-only shear reading. -/
theorem tidal_ne (h : Clock u j p ε γ) (b : Gauge u)
    (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    ∃ i j k l, tidal b γ (t,x) i j k l ≠ 0 := by
  by_contra! hh
  have hc := (on_path h.toTrajectory b ht x).self_of_nhds
  have hk : c^2/16 ≠ 0 := div_ne_zero (pow_ne_zero _ u.branch) (by norm_num)
  apply non_scalar h b ht x ((data b γ x).K t 0 0)
  refine hc.isotropic x hk ?_
  intro i j k l
  have he := sub_eq_zero.mp (hh i j k l)
  rw [riemann h.toTrajectory b ht x x,components_eq (h.pure _ ht) (h.inside _ ht) b x,
    components_eq (h.pure _ ht) (h.inside _ ht) b x] at he
  exact he

#print axioms tidal_ne
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
