import InvariantVolumeGraphTest
import InvariantVolumeGraphCell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Local fields cannot cross an inverse sine near its pole

The coefficient b is a smooth prescribed function of one coordinate
and may be chosen after the sampling is fixed. Positivity of the inverse
root is checked at every admissible configuration.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

open Thin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

private def compose (r : R) (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) : R :=
  ⟨fun x => b (eval x r),hb.comp (smooth r),fun i x => congrArg b (periodic r i x)⟩

private def detector (a : L) (r : R) (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) : L :=
  (1 + (-1:ℝ) • (region.constant r * a)^2)^2 + region.constant (compose r b hb)

private theorem detector_eval (a : L) (r : R) (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (z : Q) (x : Point) :
    eval x (region.read z (detector a r b hb)) =
      (1 - (eval x r * eval x (region.read z a))^2)^2 + b (eval x r) := by
  simp only [detector,map_add,map_mul,map_pow,map_one,map_smul,Region.read_const,
    smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  rfl

theorem crossing_test (a : L) (r : R) (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hn : ∀ x, 0 ≤ b x) (hp : ∀ x ≠ 0, 0 < b x) :
    ∃ F : Ω → ℝ, Integrable F μ ∧ (∀ w, 0 ≤ F w) ∧ ∀ w x,
      |eval x r * eval x (region.read (s.q w) a)| = 1 → 1 ≤ b (eval x r) * F w := by
  let d := detector a r b hb
  have hd (z : Q) (x : Point) : 0 < eval x (region.read z d) := by
    rw [detector_eval]
    by_cases hr : eval x r = 0
    · simp only [hr,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow]
      exact add_pos_of_pos_of_nonneg zero_lt_one (hn _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hp _ hr)
  let k := region.invRoot d hd
  let P := atom (Cell.majorant k)
  refine ⟨fun w => ‖P.val (s.q w)‖^2,
    (memLp_two_iff_integrable_sq_norm (s.mem P).1).mp (s.mem P),fun w => sq_nonneg _,?_⟩
  intro w x hx
  let z := s.q w
  have e : eval x (region.read z d) = b (eval x r) := by
    rw [detector_eval,← sq_abs (eval x r * eval x (region.read z a)),hx]
    norm_num
  have he : eval x (region.read z k) = (Real.sqrt (b (eval x r)))⁻¹ := by
    rw [Region.read_root,Density.root_eval (hd z),e]
  have hpos : 0 < b (eval x r) := e ▸ hd z x
  have h : (Real.sqrt (b (eval x r)))⁻¹ ≤ ‖P.val z‖ := by
    rw [← he,atom_apply,Complex.norm_real,Real.norm_eq_abs]
    exact (Cell.point_le k z x).trans (le_abs_self _)
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [inv_pow,Real.sq_sqrt hpos.le] at h'
  exact (inv_le_iff_one_le_mul₀ hpos).mp h' |>.trans_eq (mul_comm _ _)

private def sine (θ : ℝ) : R :=
  ⟨fun x => Real.sin (x 0-θ),((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const).sin,by
    intro j x
    by_cases hj : j = 0
    · change Real.sin ((x + (2*Real.pi) • axis j) 0 - θ) = _
      simp only [Pi.add_apply,Pi.smul_apply,axis,hj,if_true,smul_eq_mul,mul_one]
      rw [add_sub_right_comm,Real.sin_add_two_pi]
    · simp [axis,hj]⟩

private theorem sine_eval (θ : ℝ) (x : Point) (hx : x 0 = θ) (u : ℝ) :
    eval (x+u • axis 0) (sine θ) = Real.sin u := by
  change Real.sin ((x+u • axis 0) 0 - θ) = _
  simp [axis,hx]

/-- Uniform in the two other coordinates and in the sampled configuration,
outside one null set. The radius can depend on the label and the centre. -/
theorem local_weighted (a : L) (θ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ w ∂μ, ∀ x : Point, x 0 = θ → ∀ t : ℝ, |t| ≤ r →
      |Real.sin t * eval (x + t • axis 0) (region.read (s.q w) a)| ≤ 1 := by
  letI := s.finite_sampling
  let E := fun n : ℕ => {w | ∃ x : Point, x 0 = θ ∧ ∃ t : ℝ, |t| ≤ radius n ∧
    1 < |Real.sin t * eval (x + t • axis 0) (region.read (s.q w) a)|}
  suffices ∃ n, μ (E n) = 0 by
    obtain ⟨n,hn⟩ := this
    refine ⟨radius n,radius_pos n,?_⟩
    filter_upwards [show ∀ᵐ w ∂μ, w ∉ E n from by simpa [ae_iff] using hn] with w hw
    exact fun x hx t ht => le_of_not_gt fun h => hw ⟨x,hx,t,ht,h⟩
  apply null_event E
  intro b hb hn hp
  obtain ⟨F,hF,hF₀,hF'⟩ := s.crossing_test a (sine θ) b hb hn hp
  refine ⟨F,hF,hF₀,?_⟩
  rintro n w ⟨x,hx,t,ht,h⟩
  let A := region.read (s.q w) a
  let g := fun u : ℝ => |Real.sin u * eval (x+u • axis 0) A|
  have hc : Continuous g :=
    (Real.continuous_sin.mul ((smooth A).continuous.comp
      (by fun_prop : Continuous (fun u : ℝ => x+u • axis 0)))).abs
  have h₀ : g 0 = 0 := by simp [g]
  have h₁ : 1 ∈ Set.uIcc (g 0) (g t) := by
    rw [Set.uIcc_of_le (h₀.trans_le (zero_le_one.trans h.le)),h₀]
    exact ⟨zero_le_one,h.le⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hc.continuousOn h₁
  have hu' : |u| ≤ radius n := abs_le.mpr (Set.uIcc_subset_Icc
    ⟨neg_nonpos.mpr (radius_pos _).le,(radius_pos _).le⟩ (abs_le.mp ht) hu)
  refine ⟨Real.sin u,(Real.abs_sin_le_abs (x := u)).trans hu',?_⟩
  rw [← sine_eval θ x hx u]
  apply hF'
  rw [sine_eval θ x hx u]
  exact he

#print axioms crossing_test
#print axioms local_weighted
end ADM.Quantum.HJ.Oscillation.Sampling
