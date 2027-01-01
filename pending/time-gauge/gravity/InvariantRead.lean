import InvariantFirst

/-! # One sequence for every lapse and every admissible readout -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- A linear readout continuous for decay bounded by a fixed polynomial. -/
def Admissible (E : Wave →ₗ[ℂ] Y) : Prop :=
  ∀ {F : ℕ → Wave}, Decays F → Tendsto (fun n => E (F n)) atTop (𝓝 0)

theorem sample_ok {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ) :
    Admissible s.embed := fun h => h.strong s

def point (z : Q) : Wave →ₗ[ℂ] ℂ where
  toFun p := p.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem point_ok (z : Q) : Admissible (point z) := fun h => h.point z

variable {E : Wave →ₗ[ℂ] Y} (he : Admissible E)
  (u : Interaction) (Λ : ℝ) (N : R) (p : Wave) (a : L)

def withPotential := gravK N + mult a

theorem normal_expansion {n : ℕ} (hn : n ≠ 0) :
    withPotential N a (perturb u Λ n p) =
      -mult (normal u Λ N).U p + (remainder u Λ N n p + mult a (perturb u Λ n p)) := by
  rw [withPotential,LinearMap.add_apply,perturb_kinetic _ _ _ _ _ hn,add_assoc]

include he

theorem input_limit : Tendsto (fun n => E (perturb u Λ n p)) atTop (𝓝 0) :=
  he (perturb_decay u Λ p)

theorem first_limit (w : J → L) :
    Tendsto (fun n => E (Calculus.D (region.shift w) (perturb u Λ n p))) atTop (𝓝 0) :=
  he (first_decay u Λ w p)

variable [IsTopologicalAddGroup Y]

theorem normal_limit :
    Tendsto (fun n => E (withPotential N a (perturb u Λ n p))) atTop
      (𝓝 (-E (mult (normal u Λ N).U p))) := by
  have h := he ((remainder_decay u Λ N p).add (potential_decay u Λ p a))
  have e := h.const_add (-E (mult (normal u Λ N).U p))
  rw [add_zero] at e
  exact e.congr' (by
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    rw [normal_expansion _ _ _ _ _ hn,map_add E (-mult _ _),map_neg])

theorem H_limit (v : Interaction) (δ : ℝ) :
    Tendsto (fun n => E (H v δ N (perturb u Λ n p))) atTop
      (𝓝 (-E (mult (normal u Λ N).U p))) := by
  rw [H_base]
  exact normal_limit he u Λ N p (normal v δ N).U

theorem kinetic_limit : Tendsto (fun n => E (gravK N (perturb u Λ n p))) atTop
      (𝓝 (-E (mult (normal u Λ N).U p))) := by
  simpa only [withPotential,mult_zero,add_zero] using normal_limit he u Λ N p 0

#print axioms sample_ok
#print axioms point_ok
#print axioms normal_expansion
#print axioms input_limit
#print axioms first_limit
#print axioms normal_limit
#print axioms H_limit
#print axioms kinetic_limit
end ADM.Quantum.Invariant
