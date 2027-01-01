import TorusSharpHusimi

/-! # A bounded score for recovering the missing second moments -/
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

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

/-- Second moment in a single physical shear slot. Only used under integrability. -/
def moment (i : Fin 5) (h : ℝ) (z : ℂ) (x : ↥neutral) :=
  ∫ a, husimiError i h z x a ∂law AllMode

def Valid (i : Fin 5) (h : ℝ) (x : ↥neutral) : Prop :=
  ∀ z, Integrable (husimiError i h z x) (law AllMode)

def score (i : Fin 5) (z : ℂ) (b : Labels) :=
  min (‖z‖^2) (‖b (mode i)‖^2 - ‖b (mode i)-z‖^2/2)

theorem score_continuous (i : Fin 5) (z : ℂ) : Continuous (score i z) := by
  unfold score
  fun_prop

theorem score_bound (i : Fin 5) (z : ℂ) (b : Labels) : |score i z b| ≤ ‖z‖^2 := by
  refine abs_le.mpr ⟨le_min (neg_le_self (sq_nonneg _)) ?_,min_le_left _ _⟩
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (b (mode i)) z) 2
  nlinarith only [ht,sq_nonneg (‖b (mode i)‖ - ‖z‖)]

theorem score_limit (hp : Localized α ψ) (i : Fin 5) :
    Tendsto (fun h => husimi (ψ h) h (score i (α (mode i)))) (𝓝[>] 0)
      (𝓝 (‖α (mode i)‖^2)) := by
  let z := α (mode i)
  have hi (k : Fin 3) :
      AntiWick.Invariant (AntiWick.Infinite.component k) (score i z) := by
    intro r b
    simp [score,AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component,mode]
  have hc := score_continuous i z
  have he := hp.husimi_limit _ hc.measurable (score_bound i z) hi hc.continuousAt
  rwa [show score i z α = ‖α (mode i)‖^2 by simp [score,z]] at he

theorem moment_nonneg (i : Fin 5) (h : ℝ) (z : ℂ) (x : ↥neutral) :
    0 ≤ moment i h z x :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem moment_bound (hv : Valid i h x) (z : ℂ) :
    moment i h z x + 2*husimi x h (score i z) ≤ 2*moment i h 0 x := by
  have hm := diagonal_integrable (AntiWick.Infinite.Packet.scaled (score i z) h)
    (scaled_measurable (score_continuous i z).measurable h) (scaled_bound (score_bound i z) h) x.val
  have he := integral_mono ((hv z).add (hm.const_mul 2)) ((hv 0).const_mul 2) (fun b => by
    dsimp only [Pi.add_apply,AntiWick.Infinite.Packet.scaled,husimiError]
    rw [sub_zero,← mul_assoc (2:ℝ),← mul_assoc (2:ℝ),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb := min_le_right (‖z‖^2)
      (‖(Real.sqrt h • b) (mode i)‖^2 - ‖(Real.sqrt h • b) (mode i)-z‖^2/2)
    simp only [Pi.smul_apply,Complex.real_smul,score] at hb ⊢
    linarith only [hb])
  simp only [Pi.add_apply] at he
  rw [integral_add (hv z) (hm.const_mul 2),integral_const_mul,integral_const_mul] at he
  exact he
#print axioms score_continuous
#print axioms score_bound
#print axioms score_limit
#print axioms moment_nonneg
#print axioms moment_bound

end ADM.Quantum.Sharp.Free
