import TorusChoiceOperator
import TorusChoiceFlat
import TorusRead

/-! # Identical reduced chart data and distinct local clock readings -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open TorusRead (balanced read)

variable (a) (i : Fin 5) (A : Path ↥neutral)

theorem change_entry (t : ℝ) (j l : Bool) :
    ⟪low i j,(shift b ρ a i A).H t (low i l)⟫_ℂ -
      ⟪low i j,A.H t (low i l)⟫_ℂ = ⟪low i j,perturb b ρ a i (low i l)⟫_ℂ := by
  change ⟪low i j,A.H t (low i l) + perturb b ρ a i (low i l)⟫_ℂ - _ = _
  rw [inner_add_right,add_sub_cancel_left]

variable {a}

theorem off_diagonal (ha : 0 < a) (t : ℝ) :
    (⟪low i true,A.H t vacuum⟫_ℂ).re <
      (⟪low i true,(shift b ρ a i A).H t vacuum⟫_ℂ).re := by
  rw [← sub_pos,← Complex.sub_re,← low_vacuum i,change_entry]
  exact signal b ρ ha i

theorem orthogonal : ⟪low i true,vacuum⟫_ℂ = 0 := by
  refine TorusRead.ket_orthogonal (occ_neutral i true) (μ:=occ i true) (ν:=0) rfl ?_
  simp [occ]

/-- The same preparation and the same occupation detector for both paths. -/
def launch (i : Fin 5) := balanced (low i true) vacuum Complex.I

theorem launch_unit : ‖launch i‖ = 1 :=
  TorusRead.balanced_unit (low_unit i true) vacuum_unit (orthogonal i) Complex.norm_I

def reading (i : Fin 5) (A : Path ↥neutral) (κ r : ℝ) :=
  TorusRead.read A κ r (low i true) (launch i)

theorem reading_initial (κ r : ℝ) : reading i A κ r r = 1/2 := by
  rw [reading,TorusRead.read_initial]
  exact TorusRead.balanced_probability (low_unit i true) (orthogonal i) _

theorem reading_deriv (κ r : ℝ) :
    HasDerivAt (reading i A κ r) (κ * (⟪low i true,A.H r vacuum⟫_ℂ).re) r := by
  simpa only [Complex.I_mul_im] using
    TorusRead.initial_slope (low_unit i true) (orthogonal i) A κ r Complex.I

def slopeGap (a : ℝ) (i : Fin 5) (c : ℝ) :=
  rate b c * (⟪low i true,perturb b ρ a i vacuum⟫_ℂ).re

theorem gap_deriv (a c r : ℝ) :
    HasDerivAt (fun t => reading i (shift b ρ a i A) (rate b c) r t -
      reading i A (rate b c) r t) (slopeGap b ρ a i c) r := by
  refine ((reading_deriv i (shift b ρ a i A) (rate b c) r).sub
    (reading_deriv i A (rate b c) r)).congr_deriv ?_
  rw [← mul_sub,← Complex.sub_re,← low_vacuum i,change_entry]
  rfl

theorem gap_ne (ha : 0 < a) (hc : c ≠ 0) : slopeGap b ρ a i c ≠ 0 :=
  mul_ne_zero (rate_ne b hc) (signal b ρ ha i).ne'

theorem gap_small (ha : 0 < a) (c : ℝ) :
    |slopeGap b ρ a i c| ≤ |rate b c| * tail b ρ a := by
  rw [slopeGap,abs_mul,abs_of_pos (signal b ρ ha i),← low_vacuum i]
  exact mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (perturb_small b ρ ha i true false)) (abs_nonneg _)

theorem gap_flat (ha : 0 < a) (n : ℕ) (c : ℝ) {α : Type} {l : Filter α}
    (F : α → ScaleTT.Frame) (hd : Tendsto (fun j => (F j).hbar) l (𝓝 0)) :
    Tendsto (fun j => |slopeGap (F j) ρ a i c| / (F j).hbar^n) l (𝓝 0) := by
  have ht := (tail_flat ρ ha (n+1) F hd).const_mul |(-4:ℝ)/c|
  rw [mul_zero] at ht
  refine squeeze_zero (fun j => div_nonneg (abs_nonneg _) (pow_pos (F j).hbar_pos _).le)
    (fun j => ?_) ht
  refine (div_le_div_of_nonneg_right (gap_small (F j) ρ i ha c)
    (pow_pos (F j).hbar_pos n).le).trans_eq ?_
  rw [rate,abs_div,abs_of_pos (F j).hbar_pos,pow_succ]
  ring

theorem distinct_near (ha : 0 < a) (hc : c ≠ 0) (r : ℝ) :
    ∀ᶠ t in 𝓝[≠] r, reading i (shift b ρ a i A) (rate b c) r t ≠
      reading i A (rate b c) r t := by
  filter_upwards [(gap_deriv b ρ i A a c r).eventually_ne (c:=0)
    (gap_ne b ρ i ha hc)] with t ht
  exact sub_ne_zero.mp ht

/-- In particular the alternatives are distinct even modulo a scalar phase.
The fixed detector has a different reading throughout a punctured neighborhood. -/
theorem nonunique (ha : Window u a) (hc : c ≠ 0) (r : ℝ) :
    (⟪low i true,(continuum b ρ ha).H r vacuum⟫_ℂ).re <
      (⟪low i true,(alternative b ρ ha i).H r vacuum⟫_ℂ).re ∧
    deriv (reading i (alternative b ρ ha i) (rate b c) r) r -
      deriv (reading i (continuum b ρ ha) (rate b c) r) r = slopeGap b ρ a i c ∧
    slopeGap b ρ a i c ≠ 0 ∧
    (∀ᶠ t in 𝓝[≠] r, reading i (alternative b ρ ha i) (rate b c) r t ≠
      reading i (continuum b ρ ha) (rate b c) r t) := by
  refine ⟨off_diagonal b ρ i _ ha.pos r,?_,gap_ne b ρ i ha.pos hc,
    distinct_near b ρ i _ ha.pos hc r⟩
  rw [(reading_deriv _ _ _ _).deriv,(reading_deriv _ _ _ _).deriv,
    ← mul_sub,← Complex.sub_re,← low_vacuum i,alternative,change_entry]
  rfl

theorem sections_gap (ha : Window u a) (S : Finset Site) (r : ℝ) :
    HasDerivAt (fun t => reading i (sections b ρ ha i S) (rate b c) r t -
      reading i (cylinder b ρ ha S) (rate b c) r t) (slopeGap b ρ a i c) r :=
  gap_deriv b ρ i _ _ _ _

#print axioms launch_unit
#print axioms reading_initial
#print axioms gap_deriv
#print axioms gap_flat
#print axioms nonunique
#print axioms sections_gap

end ADM.Quantum.TorusAtlas.Clip.Choice
