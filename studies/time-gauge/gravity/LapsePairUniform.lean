import LapsePairControl

/-! # Uniform amplitude bounds and the order-zero test -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {D : Ω → R →ₗ[ℝ] ℝ} {β : ℝ}
open JetWard.Regulated (jet_bound jet)
def Uniform (p : R) (C : ℝ) : Prop := ∀ x, |eval x p| ≤ C

theorem uniform (p : R) : ∃ C, 0 ≤ C ∧ Uniform p C := by
  obtain ⟨C,hC,hp⟩ := jet_bound 0 p
  exact ⟨C,hC,fun x => by simpa only [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hp x⟩

theorem co_bound (t : Turn) (n : ℕ) (x : Point) : |eval x (co t n)| ≤ 1 := by
  have he := congrArg (eval x) (circle t n)
  simp only [map_add,map_one,map_mul] at he
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  nlinarith [sq_nonneg (eval x (si t n))]

theorem si_bound (t : Turn) (n : ℕ) (x : Point) : |eval x (si t n)| ≤ 1 := by
  have he := congrArg (eval x) (circle t n)
  simp only [map_add,map_one,map_mul] at he
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  nlinarith [sq_nonneg (eval x (co t n))]

theorem bound_C {B : ℝ} (h : Uniform P.w B) (n : ℕ) : Uniform (P.C n) B := by
  intro x
  rw [Patch.C,map_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (co_bound _ _ _)).trans (h _)

theorem bound_S {B : ℝ} (h : Uniform P.w B) (n : ℕ) : Uniform (P.S n) B := by
  intro x
  rw [Patch.S,map_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (si_bound _ _ _)).trans (h _)

/-- A bound on uniformly bounded tests, without differentiating either
argument, is already too small. -/
def OrderZero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Study R E) (l m : R) :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p q, Uniform p B → Uniform q B → |bracket l m u p q| ≤ C

theorem OrderZero.control (h : OrderZero u l m) : Controlled (P.probes u) := by
  obtain ⟨B,hb,hB⟩ := uniform P.w
  obtain ⟨C,hc,hC⟩ := h B hb
  exact by_modes P hc (fun n j => (le_abs_self _).trans
    (hC _ _ (bound_S P hB n) (bound_C P hB j)))
#print axioms uniform
#print axioms co_bound
#print axioms si_bound
#print axioms bound_C
#print axioms bound_S
#print axioms OrderZero.control

end ADM.LapseShell.Dual
