import SliceHorizonRectangle

/-! # Exact minimax error among balanced words of bounded strength -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
def error (w v : Word) (a θ φ : ℝ) := max (1-plus w v a θ) (plus w v a φ)

def errors (n : ℕ) (θ φ : ℝ) : Set ℝ :=
  {e | ∃ w v : Word, ∃ a : ℝ, Closed w v ∧ w.length ≤ n ∧ v.length ≤ n ∧
    error w v a θ φ = e}

/-- Worst of the two misclassification risks. Each coherent path uses
    at most 2 m bounded pulses. The phase can depend on both hypotheses. -/
theorem minimax (m : ℕ) (θ φ : ℝ) :
    IsLeast (errors (2*m) θ φ) ((1-visibility (m^2 * |θ-φ|))/2) := by
  constructor
  · obtain ⟨w,v,a,h,h₁,h₂,h₃,h₄⟩ := attain m θ φ
    refine ⟨w,v,a,h,h₁.le,h₂.le,?_⟩
    rw [error,h₃,h₄]
    apply max_eq_right
    linarith
  rintro _ ⟨w,v,a,h,h₁,h₂,rfl⟩
  have he := (abs_le.mp (h.cap h₁ h₂ a θ φ)).2
  rw [show ((↑(2*m) : ℝ)^2 / 4) = (m:ℝ)^2 by push_cast; ring] at he
  unfold error
  linarith only [he,le_max_left (1-plus w v a θ) (plus w v a φ),
    le_max_right (1-plus w v a θ) (plus w v a φ)]

theorem perfect_iff (m : ℕ) (θ φ : ℝ) :
    (0:ℝ) ∈ errors (2*m) θ φ ↔ π ≤ m^2 * |θ-φ| := by
  have hp := minimax m θ φ
  have he := visibility_one (mul_nonneg (sq_nonneg (m:ℝ)) (abs_nonneg (θ-φ)))
  constructor
  · intro hz
    apply he.mp
    have hl : visibility (m^2 * |θ-φ|) ≤ 1 := Real.sin_le_one _
    linarith only [hl,hp.2 hz]
  intro hg
  have hl := hp.1
  rw [he.mpr hg,sub_self,zero_div] at hl
  exact hl
#print axioms minimax
#print axioms perfect_iff

end ADM.Slice.GraphFlux.ProperNormal.Horizon
