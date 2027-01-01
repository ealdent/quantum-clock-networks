import LapseFirstUniform

/-! # The weak bracket tested only on sums of adjacent modes -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

theorem skew_eq (h : One.Readout u A) (n : ℕ) :
    (P.probes u).skew (ray n) 0 = bracket l m u (sx P n) (cx P n) := by
  have add (L p q) : u.hit L (p+q) = u.hit L p + u.hit L q := map_add (One.hitMap h L) _ _
  rw [P.skew,sx,cx]
  simp only [bracket,add,realPair,inner_add_left,inner_add_right,Complex.add_re]
  ring

def measured (u : Study R (Torus.State μ F)) (A D : Ω → R →ₗ[ℝ] ℝ)
    (n : ℕ) (z : Ω) := D z (probe P (A z) n) * ρ u.ψ.val z

theorem measured_eq (n : ℕ) (z : Ω) :
    measured P u A D n z =
      (1 / Band.r n) * (wedge (A z) (D z) (sx P n) (cx P n) * ρ u.ψ.val z) := by
  simp only [measured,probe,cross,wedge,map_smul,map_sub,smul_eq_mul]
  ring

def Edges (u : Study R (Torus.State μ F)) (A D : Ω → R →ₗ[ℝ] ℝ) (β : ℝ) :=
  ∀ n, Integrable (measured P u A D n) μ ∧
    (P.probes u).skew (ray n) 0 / Band.r n =
      β/2 * ∫ z, measured P u A D n z ∂μ

theorem edges (h : One.Readout u A) (hs : Spatial u l m A D β) : Edges P u A D β := by
  intro n
  obtain ⟨hi,he⟩ := hs (sx P n) (cx P n)
  constructor
  · exact (hi.const_mul (1/Band.r n)).congr (Eventually.of_forall fun z => (measured_eq P n z).symm)
  · rw [skew_eq P h,he]
    simp only [measured_eq,integral_const_mul]
    ring

#print axioms skew_eq
#print axioms measured_eq
#print axioms edges

end ADM.LapseShell.First
