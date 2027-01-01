import TorusGravitonInputFiniteModes

/-! # Weighted second moments of a neutral input -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site idx)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (TotalBound ModeBound)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots data)
open TorusAtlas.Clip.Boundary (particles)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open Noise
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
variable {s c a d m B : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {x : ↥neutral} {F : Labels → Slots}

/-- Husimi density on the full countable product, without normalising the input. -/
def inputMass (v : Space) (z : Labels) := ‖analyze AllMode v z‖^2

theorem inputMass_nonneg (v : Space) (z : Labels) : 0 ≤ inputMass v z := sq_nonneg _

theorem inputMass_integrable (v : Space) : Integrable (inputMass v) (law AllMode) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)

structure InputMoments (v : Space) (B : ℝ) : Prop where
  pos : 0 < B
  mass : (∫ z, inputMass v z ∂law AllMode) ≤ B
  mode : ∀ i : AllMode, Integrable (fun z : Labels => ‖z i‖^2 * inputMass v z) (law AllMode) ∧
    (∫ z : Labels, ‖z i‖^2 * inputMass v z ∂law AllMode) ≤ B

variable {v : Space}

theorem inputMoments_of_modes {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ModeBound v i C) :
    InputMoments v (1 + ‖v‖^2 + C) := by
  refine ⟨by positivity,?_,fun i => ⟨(h i).moment.1, (h i).moment.2.trans (by linarith)⟩⟩
  rw [show (∫ z, inputMass v z ∂law AllMode) = ‖v‖^2 from AntiWick.Infinite.resolution_sq v]
  linarith

theorem InputMoments.capped (h : InputMoments v B) {f : Labels → ℝ} (hc : Continuous f)
    {b : ℝ} (hb : ∀ z, |f z| ≤ b) :
    Integrable (fun z => f z ^ 2 * inputMass v z) (law AllMode) ∧
      (∫ z, f z ^ 2 * inputMass v z ∂law AllMode) ≤ b ^ 2 * B := by
  have hs (z) : f z ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  letI := AntiWick.Infinite.allMode_countable
  have hi := AntiWick.Infinite.diagonal_integrable (fun z => f z ^ 2)
    (hc.pow 2).measurable (C:=b^2) (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact hs z) v
  refine ⟨hi,(integral_mono hi ((inputMass_integrable v).const_mul (b^2))
    (fun z => mul_le_mul_of_nonneg_right (hs z) (inputMass_nonneg v z))).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.mass (sq_nonneg _)

theorem InputMoments.pair_second (h : InputMoments v B) {f : Labels → ℝ}
    (hf : Integrable (fun z => f z ^ 2 * inputMass v z) (law AllMode))
    (l r : AllMode) (t : ℝ) (hb : ∀ z, |f z| ≤ |t| * (‖z l‖ + ‖z r‖)) :
    (∫ z, f z ^ 2 * inputMass v z ∂law AllMode) ≤ 4 * t ^ 2 * B := by
  obtain ⟨hl,el⟩ := h.mode l
  obtain ⟨hr,er⟩ := h.mode r
  calc
    _ ≤ ∫ z : Labels, (2 * t ^ 2) *
        (‖z l‖ ^ 2 * inputMass v z + ‖z r‖ ^ 2 * inputMass v z) ∂law AllMode := by
      refine integral_mono hf ((hl.add hr).const_mul _) fun z => ?_
      rw [← add_mul,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (inputMass_nonneg v z)
      have he := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
      rw [sq_abs,mul_pow,sq_abs] at he
      refine he.trans ?_
      rw [mul_comm 2,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z l‖ - ‖z r‖)]) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hl hr]
      exact (mul_le_mul_of_nonneg_left (add_le_add el er) (by positivity)).trans_eq (by ring)

#print axioms inputMoments_of_modes
#print axioms InputMoments.capped
#print axioms InputMoments.pair_second

end ADM.Quantum.Osgood.Pair
