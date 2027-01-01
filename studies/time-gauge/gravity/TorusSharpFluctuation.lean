import TorusSharpBackground

/-! # Uniform finite-time control of all centered shear norms -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

variable {d κ r : ℝ} {L : Op D} {A : Path ↥neutral}
  {B : ℝ → ↥neutral →L[ℂ] ↥neutral} {u' : ↥neutral}

/-- At physical scale the distance to any scalar multiple can change by
at most an integrated uniform bound on the force. -/
theorem Evolves.fluctuation (law : Evolves A κ L d B)
    (hy : Scaled L d x y) (hz : Scaled L d (A.U κ r t x) u')
    {C : ℝ} (hc : ∀ z ∈ uIcc r t, ‖B z‖ ≤ C) (z : ℂ) :
    |‖u' - z • A.U κ r t x‖ - ‖y - z • x‖| ≤ |t-r| * C * ‖x‖ := by
  obtain ⟨Y,_,hY⟩ := law.advance r hy
  rw [Scaled.unique law.symmetric law.nonzero hz (hY t).1,← A.U_norm κ r t (y - z • x)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [map_sub,map_smul,sub_sub_sub_cancel_right]
  exact (hY t).2.2 C hc

open AntiWick.Infinite (physical_norm)

theorem rate_bound (ρ : TorusQuantum.Width) (w : Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ScaleTT.Frame) (i : Fin 5) (h t : ℝ),
      ‖rate (velocityQ β ρ w i) h t‖ ≤ C ∧ ‖rate (velocityP β ρ w i) h t‖ ≤ C := by
  let b := (Clock.response_cap ρ w).choose
  let q := |Real.sqrt 2 / ρ.val / 2| * (b * ‖Complex.I‖)
  let p := |-(Real.sqrt 2 * ρ.val / 2)| * (b * ‖(1:ℂ)‖)
  have hb : 0 ≤ b := (Clock.response_cap ρ w).choose_spec.1
  have hq : 0 ≤ q := by unfold q; positivity
  refine ⟨max q p,hq.trans (le_max_left _ _),?_⟩
  intro β i h t
  have hk (F : ℝ → Detector) : ‖rate F h t‖ ≤ (F t).cap :=
    physical_norm _ _ ((F t).dilate (Real.sqrt h)).bounded
      ((F t).dilate (Real.sqrt h)).invariant
  exact ⟨(hk (velocityQ β ρ w i)).trans (le_max_left q p),
    (hk (velocityP β ρ w i)).trans (le_max_right q p)⟩

#print axioms Evolves.fluctuation
#print axioms rate_bound

end ADM.Quantum.Sharp.Free
