import VariationCell

/-!
# First variations of smooth periodic scalar fields

The difference quotient, filled in by the proposed derivative at zero,
must be jointly continuous at every point of the central slice. This
requires no norm or differentiability structure on the field algebra.
-/

noncomputable section
namespace TorusSpace
open Filter Set
open scoped Topology

def secant (F : ℝ → R) (f : R) (t : ℝ) : R :=
  if t = 0 then f else t⁻¹ • (F t - F 0)

@[simp] theorem secant_zero (F : ℝ → R) (f : R) : secant F f 0 = f := if_pos rfl

theorem secant_eval (F : ℝ → R) (f : R) (x : Point) {t : ℝ} (h : t ≠ 0) :
    eval x (secant F f t) = (eval x (F t) - eval x (F 0)) / t := by
  rw [secant, if_neg h, map_smul, map_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]

def Variation (F : ℝ → R) (f : R) : Prop :=
  ∀ x : Point, ContinuousAt (fun y : ℝ × Point => eval y.2 (secant F f y.1)) (0, x)

namespace Variation
variable {F G : ℝ → R} {f g : R}

theorem fixed (a : R) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 a) (0, x) :=
  ((smooth a).continuous.comp continuous_snd).continuousAt

theorem joint (h : Variation F f) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (F y.1)) (0, x) := by
  refine ((fixed (F 0) x).add (continuousAt_fst.mul (h x))).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · rw [secant_eval _ _ _ e]
    field_simp
    ring

theorem congr (h : Variation F f) (e : F =ᶠ[𝓝 0] G) : Variation G f := by
  intro x
  refine (h x).congr ?_
  filter_upwards [continuousAt_fst.tendsto.eventually e] with y hy
  rw [secant, secant, hy, e.self_of_nhds]

theorem const (a : R) : Variation (fun _ => a) 0 := by
  intro x
  simpa [secant] using
    (show ContinuousAt (fun _ : ℝ × Point => (0 : ℝ)) (0, x) from continuousAt_const)

theorem line (a b : R) : Variation (fun t : ℝ => a + t • b) b := by
  intro x
  refine (fixed b x).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · rw [secant_eval _ _ _ e]
    simp only [map_add, map_smul, smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]
    field_simp

theorem add (h : Variation F f) (k : Variation G g) :
    Variation (fun t => F t + G t) (f + g) := by
  intro x
  refine ((h x).add (k x)).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · simp only [secant_eval _ _ _ e, map_add]
    ring

theorem neg (h : Variation F f) : Variation (fun t => -F t) (-f) := by
  intro x
  refine (h x).neg.congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · simp only [secant_eval _ _ _ e, map_neg]
    ring

theorem sub (h : Variation F f) (k : Variation G g) :
    Variation (fun t => F t - G t) (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Variation F f) (k : Variation G g) :
    Variation (fun t => F t * G t) (f * G 0 + F 0 * g) := by
  intro x
  refine (((h x).mul (k.joint x)).add ((fixed (F 0) x).mul (k x))).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · simp only [secant_eval _ _ _ e, map_mul]
    ring

theorem smul (h : Variation F f) (c : ℝ) : Variation (fun t => c • F t) (c • f) := by
  intro x
  have a : ContinuousAt (fun _ : ℝ × Point => c) (0,x) := continuousAt_const
  refine (a.mul (h x)).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp [e]
  · simp only [secant_eval _ _ _ e, map_smul, smul_eq_mul]
    ring

theorem positive (h : Variation F f) (p : ∀ x, 0 < eval x (F 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 0 < eval x (F t) := by
  apply uniform_cell F (fun v => 0 < v)
  intro x
  exact (h.joint x).tendsto.eventually (lt_mem_nhds (p x))

#print axioms joint
#print axioms congr
#print axioms const
#print axioms line
#print axioms add
#print axioms neg
#print axioms sub
#print axioms mul
#print axioms smul
#print axioms positive
end Variation
end TorusSpace
