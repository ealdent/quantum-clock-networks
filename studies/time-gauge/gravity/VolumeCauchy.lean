import VolumeOperator

/-! # A selected family of exact Wheeler–DeWitt solutions

The condition Ψ_V = iκ Ψ applies on V = 1 only. It does not
postulate an eigenvalue of the variable-coefficient shape operator.
-/
noncomputable section
namespace ADM.Cone.Volume
open Set KG
set_option maxHeartbeats 850000

def history (v κ q : ℝ) (g : ℝ → ℂ) := pull (evolve v (U κ q) κ g)

structure Starts (κ : ℝ) (g : ℝ → ℂ) (Ψ : Field) : Prop where
  value : ∀ x, Ψ (1,x) = g x
  normal : ∀ x, dt Ψ (1,x) = Complex.I * (κ:ℂ) * g x

variable {g : ℝ → ℂ} {v κ q : ℝ} {Ψ : Field}

theorem history_physical (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g) :
    Physical v κ q (history v κ q g) :=
  (physical_iff (evolution_c2 v (U_c1 κ q) hg (initialVelocity_c1 κ hg)) v κ q).mpr
    (evolution_eq hv (U_c1 κ q) hg (initialVelocity_c1 κ hg))

theorem history_starts (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g) :
    Starts κ g (history v κ q g) := by
  have hh := initialVelocity_c1 κ hg
  have hu := U_c1 κ q
  constructor
  · intro x
    rw [history, trace, evolve, evolution_trace v hu hg hh]
  · intro x
    rw [history, evolve, velocity (evolution_c2 v hu hg hh),
      evolution_velocity hv hu hg hh, evolution_trace v hu hg hh, initialVelocity]
    ring

theorem lift_starts (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) :
    (∀ x, lift Ψ (0,x) = g x) ∧ (∀ x, dt (lift Ψ) (0,x) = initialVelocity κ g x) := by
  have ht (x : ℝ) : lift Ψ (0,x) = g x := by
    rw [← trace (lift Ψ) x, pull_lift Ψ one_pos, hi.value]
  refine ⟨ht, fun x => ?_⟩
  have h := velocity (lift_c2 hp.smooth) x
  rw [dt_local (fun _ hr => pull_lift Ψ hr) one_pos, hi.normal, ht] at h
  rw [initialVelocity]
  linear_combination -h

theorem lift_unique (hv : v ≠ 0) (hg : ContDiff ℝ 2 g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) :
    lift Ψ = evolve v (U κ q) κ g :=
  evolution_unique hv (U_c1 κ q) hg (initialVelocity_c1 κ hg) (lift_c2 hp.smooth)
    (equation_lift hp) (lift_starts hp hi).1 (lift_starts hp hi).2

theorem history_unique (hv : v ≠ 0) (hg : ContDiff ℝ 2 g)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) :
    EqOn Ψ (history v κ q g) positive := by
  intro p hp'
  rw [history, ← lift_unique hv hg hp hi]
  exact (pull_lift Ψ hp' p.2).symm

/-- Existence and uniqueness on the open physical half-plane, for arbitrary
twice continuously differentiable profiles, with no boundary at finite x. -/
theorem volume_cauchy (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g) :
    ∃ Ψ, Physical v κ q Ψ ∧ Starts κ g Ψ ∧
      ∀ Φ, Physical v κ q Φ → Starts κ g Φ → EqOn Φ Ψ positive :=
  ⟨_, history_physical hv κ q hg, history_starts hv κ q hg,
    fun _ hp hi => history_unique hv hg hp hi⟩

#print axioms history_physical
#print axioms history_starts
#print axioms lift_starts
#print axioms lift_unique
#print axioms history_unique
#print axioms volume_cauchy
end ADM.Cone.Volume
