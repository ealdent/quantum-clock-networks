import LatticeChargeFormula
import LatticeChargeLimit
import ShapeSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Local-in-parameter smoothness suffices for the obstruction

No regularity is asked of the fields outside some parameter interval
containing zero. A smooth cutoff permits use of the global mixed-
derivative criterion from ShapeSmooth. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000
open scoped ContDiff

private def cutoff (δ t : ℝ) : ℝ := t * Real.smoothTransition (2 - 2*t^2/δ^2)

private theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.mul (h.comp (f := fun t : ℝ => 2 - 2*t^2/δ^2) (by fun_prop))

private theorem cutoff_lt {δ : ℝ} (hd : 0 < δ) (t : ℝ) : |cutoff δ t| < δ := by
  unfold cutoff
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases lt_or_ge |t| δ with ht|ht
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)) ht
  · have h : 2 - 2*t^2 / δ^2 ≤ 0 := by
      rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos hd)]
      nlinarith [sq_abs t,sq_le_sq' (by linarith : -|t| ≤ δ) ht]
    rw [Real.smoothTransition.zero_of_nonpos h,mul_zero]
    exact hd

private theorem cutoff_id (δ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, cutoff δ t = t := by
  have h : Continuous (fun t : ℝ => 2 - 2*t^2/δ^2) := by fun_prop
  have e : 1 < (2 - 2*(0:ℝ)^2/δ^2) := by norm_num
  filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds e)] with t ht
  rw [cutoff,Real.smoothTransition.one_of_one_le (le_of_lt ht),mul_one]

/-- Smooth in the parameter and spatial coordinates on an interval about
zero. Here t is the amplitude of the variation, not a spacetime coordinate. -/
def SmoothSlice (F : ℝ → R) (f : R) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ ∞ (ShapeTime.joint F) {y : ℝ × Point | |y.1| < δ}) ∧
  ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0

theorem SmoothSlice.jets {F : ℝ → R} {f : R} (h : SmoothSlice F f) : JetVariation F f := by
  obtain ⟨⟨δ,hd,he⟩,hh⟩ := h
  let G := fun t => F (cutoff δ t)
  have hG : ContDiff ℝ ∞ (ShapeTime.joint G) :=
    he.comp_contDiff (f := fun y : ℝ × Point => (cutoff δ y.1,y.2))
      (((cutoff_smooth δ).comp contDiff_fst).prodMk contDiff_snd) (fun _ => cutoff_lt hd _)
  have e : G =ᶠ[𝓝 0] F := (cutoff_id δ).mono (fun _ ht => congrArg F ht)
  exact (ShapeTime.smooth_jets hG fun x =>
    (hh x).congr_of_eventuallyEq (e.mono fun _ ht => congrArg (eval x) ht)).congr e

/-- A genuine path with prescribed phase-space tangent, still arbitrary
at quadratic and higher orders. P is the full canonical momentum. -/
structure Extension (s c : ℝ) (S : Finset Site) (x p : Data)
    (z : ℝ → Q) (P : ℝ → Fields J) : Prop where
  start : z 0 = rescale s background
  initial : P 0 = movedMomentum c (z 0) 0
  config : ∀ i, SmoothSlice (fun t => (z t).val i) ((Real.exp s • synth S x) i)
  momentum : ∀ i, SmoothSlice (fun t => P t i)
    (movedTangent c (z 0) (Real.exp s • synth S x) (Real.exp (-s) • synth S p) i)

variable {s c : ℝ} {S : Finset Site} {x p : Data} {z : ℝ → Q} {P : ℝ → Fields J}

theorem Extension.quadratic (h : Extension s c S x p z P) (j : I) :
    Tendsto (fun t => spatial (z t) (P t) (axisShift j) / t^2)
      (𝓝[≠] 0) (𝓝 (charge S x p j)) := by
  rw [← scaled_charge s]
  exact physical_limit s c j h.start h.initial (by rw [map_smul,projected_synth])
    (fun i => (h.config i).jets) (fun i => (h.momentum i).jets.base)

theorem Extension.necessary (h : Extension s c S x p z P)
    (d : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j, spatial (z t) (P t) (axisShift j) = 0) :
    charge S x p = 0 := by
  funext j
  apply tendsto_nhds_unique (h.quadratic j)
  apply tendsto_const_nhds.congr'
  filter_upwards [d] with t ht
  rw [ht,zero_div]
  rfl

/-- In particular the actual ADM shift equations, on a symmetric
momentum field and the given scalar component, imply all three charges. -/
theorem Extension.metric_necessary {W : ℝ → State R}
    (h : Extension s c S x p z (fun t => pack ((W t).P,(W t).ρ)))
    (hφ : ∀ᶠ t in 𝓝[≠] (0:ℝ), (W t).φ = phi (z t))
    (d : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ X, (g (z t)).D (W t) integral X = 0) :
    charge S x p = 0 := by
  apply h.necessary
  filter_upwards [hφ,d] with t he ht j
  have e := ht (axisShift j)
  rw [Metric.D,he] at e
  rw [spatial_eq (z t) (pack ((W t).P,(W t).ρ)) (axisShift j) (W t).sym (W t).V (W t).Vφ]
  exact e

theorem Extension.residual (h : Extension s c S x p z P) {j : I} (hq : charge S x p j ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      |charge S x p j| / 2 * t^2 < |spatial (z t) (P t) (axisShift j)| := by
  have e := (h.quadratic j).abs.eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr hq)))
  filter_upwards [e,self_mem_nhdsWithin] with t ht hne
  change _ < |spatial (z t) (P t) (axisShift j) / t^2| at ht
  rw [abs_div,abs_of_nonneg (sq_nonneg t)] at ht
  exact (lt_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from hne))).mp ht

#print axioms Extension.metric_necessary
#print axioms Extension.residual
#print axioms SmoothSlice.jets
#print axioms Extension.quadratic
#print axioms Extension.necessary
end ADM.Quantum.LatticeCharge
