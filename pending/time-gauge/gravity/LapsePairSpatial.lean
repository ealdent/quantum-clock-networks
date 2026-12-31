import LapsePairUniform

/-! # A weak spatial law with a possibly singular order-zero response -/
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
def wedge (a d : R →ₗ[ℝ] ℝ) (p q : R) :=
  a p * d q - d p * a q

/-- The real matrix element after cancellation of the term acting
on the state itself, in the convention β/2. The coefficient can
absorb the sign convention for the shift. -/
def Spatial (u : Study R (Torus.State μ F)) (l m : R)
    (A D : Ω → R →ₗ[ℝ] ℝ) (β : ℝ) :=
  ∀ p q, Integrable (fun z => wedge (A z) (D z) p q * ρ u.ψ.val z) μ ∧
    bracket l m u p q = β/2 *
      ∫ z, wedge (A z) (D z) p q * ρ u.ψ.val z ∂μ

theorem Spatial.reverse (h : Spatial u l m A D β) : Spatial u m l A D (-β) := by
  intro p q
  obtain ⟨ha,hb⟩ := h p q
  refine ⟨ha,?_⟩
  rw [bracket] at hb ⊢
  linarith only [hb]

def MeasureBound (D : Ω → R →ₗ[ℝ] ℝ) (B : Ω → ℝ) :=
  ∀ z p c, 0 ≤ c → Uniform p c → |D z p| ≤ B z * c

theorem measure_wedge {B : Ω → ℝ} (h : One.Readout u A) (hd : MeasureBound D B)
    {b : ℝ} (hb : 0 ≤ b) {p q : R} (hp : Uniform p b) (hq : Uniform q b)
    (z : Ω) :
    |wedge (A z) (D z) p q| ≤ (2*b^2) * B z := by
  have ha (f) (hf : Uniform f b) : |A z f| ≤ b :=
    le_of_sq_le_sq (by rw [sq_abs]; exact (h.cs _ _).trans (One.test_volume_sq hb hf)) hb
  have h₁ := mul_le_mul (hd z p b hb hp) (ha q hq) (abs_nonneg _)
    ((abs_nonneg _).trans (hd z p b hb hp))
  have h₂ := mul_le_mul (hd z q b hb hq) (ha p hp) (abs_nonneg _)
    ((abs_nonneg _).trans (hd z q b hb hq))
  rw [wedge]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₂]
#print axioms Spatial.reverse
#print axioms measure_wedge

end ADM.LapseShell.Dual
