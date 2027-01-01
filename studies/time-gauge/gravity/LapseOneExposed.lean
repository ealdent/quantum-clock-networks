import LapseOneWindow

/-! # The contact sees exactly the positive volume in the window -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
def exposed (d : Density Ω) (l e : R) (r : ℝ) (z : Ω) :=
  r * smear (charge d z) (l*e*e)

theorem Window.exposed_nonneg (h : Window l e r) (d : Density Ω) (z : Ω) :
    0 ≤ exposed d l e r z := by
  simpa only [one_mul] using h.charge d z 1

/-- The exact spatial support seen by the whole ray pair. -/
theorem Window.exposed_zero (h : Window l e r) (d : Density Ω) (z : Ω) :
    exposed d l e r z = 0 ↔ ∀ᵐ x ∂ν, sample e x ≠ 0 → d.v z x = 0 := by
  change r * (∫ x, sample (l*e*e) x * (Cap.charge d z).f x ∂ν) = 0 ↔ _
  rw [← integral_const_mul]
  have hn : ∀ᵐ x ∂ν, 0 ≤ r * (sample (l*e*e) x * (Cap.charge d z).f x) := by
    filter_upwards [(Cap.charge d z).pos] with x hx
    rw [← mul_assoc]
    exact mul_nonneg (h.nonneg_sq _) hx
  rw [integral_eq_zero_iff_of_nonneg_ae hn
    (((Cap.charge d z).integrable (l*e*e)).const_mul r)]
  apply eventually_congr
  filter_upwards [d.nn z] with x hx
  change r * (sample (l*e*e) x * Cap.c (d.v z x)) = 0 ↔ _
  rw [← mul_assoc,mul_eq_zero,Cap.c_zero hx]
  by_cases he : sample e x = 0
  · change eval (Cap.loc x) e = 0 at he
    simp [sample,map_mul,he]
  · exact (or_iff_right (h.sign_sq _ he).ne').trans
      ⟨fun hz _ => hz,fun hz => hz he⟩

theorem Window.exposed_pos (h : Window l e r) (d : Density Ω) (z : Ω) :
    0 < exposed d l e r z ↔ ¬ ∀ᵐ x ∂ν, sample e x ≠ 0 → d.v z x = 0 := by
  rw [← h.exposed_zero,lt_iff_le_and_ne,ne_comm]
  exact and_iff_right (h.exposed_nonneg d z)
#print axioms Window.exposed_nonneg
#print axioms Window.exposed_zero
#print axioms Window.exposed_pos

end ADM.LapseShell.One
