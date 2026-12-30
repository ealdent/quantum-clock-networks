import EmbeddingBridge
import EmbeddingFields

/-!
# The inverse radial metric is a noncentral coefficient

Spatial deformations differentiate the field-dependent factor in [H,H].
The resulting density law is δ_S q = S q' − 2 S' q for q = Λ⁻².
This file proves the corresponding multiplication-operator commutator
and evaluates it on genuine smooth embeddings.
-/

noncomputable section
namespace Schwarzschild.EmbeddingAlgebra

open JetTest Frame
open scoped ContDiff

variable {I : Type} [Finite I] {x : Jets I}

/-- Derivative of the proper radial length, in any direction of the jet space. -/
theorem length_deriv (m : Mass) (i : I) (hx : x ∈ (patch I).good) (P : Vector (Index I)) :
    δ P (fun y => (point m i y).L) x = (point m i x).dL (variation m i x (P x)) := by
  have hw := (smooth_w m i).line hx P
  rw [vary_w m i hx P] at hw
  have hu := line_coord x (P x) (atJet i false 1)
  have hv := line_coord x (P x) (atJet i true 1)
  have hz : - (point m i (x + (0 : ℝ) • P x)).w *
      (x + (0 : ℝ) • P x) (atJet i false 1) * (x + (0 : ℝ) • P x) (atJet i true 1) ≠ 0 := by
    simp only [zero_smul, add_zero]; exact (spacelike m i hx).ne'
  have e := ((((hw.fun_neg.fun_mul hu).fun_mul hv).sqrt hz).deriv)
  simp only [zero_smul, add_zero] at e
  refine e.trans ?_
  dsimp [Point.dL, Point.L, point, variation]
  ring

def inverse (m : Mass) (i : I) (x : Jets I) := raised m unit i x

theorem inverse_deriv (m : Mass) (i : I) (hx : x ∈ (patch I).good) (P : Vector (Index I)) :
    δ P (inverse m i) x =
      -2 * (point m i x).dL (variation m i x (P x)) / (point m i x).L ^ 3 := by
  have l := ((point m i x).length_pos (spacelike m i hx)).ne'
  have d := (smooth_L m i).line hx P
  rw [length_deriv m i hx P] at d
  have e := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (d.fun_pow 2)
    (by simp only [zero_smul, add_zero]; exact pow_ne_zero _ l)).deriv
  simp only [zero_smul, add_zero] at e
  refine e.trans ?_
  field_simp
  ring

/-- The coefficient has exactly the radial contravariant tensor law. -/
theorem tensor_law (m : Mass) (S : Profile) (i : I) (hx : x ∈ (patch I).good) :
    δ (prolong (move m ⟨zero, S⟩)) (inverse m i) x =
      S.val (x (label i)) * δ JetTest.radial (inverse m i) x -
        2 * deriv S.val (x (label i)) * inverse m i x := by
  have l := ((point m i x).length_pos (spacelike m i hx)).ne'
  rw [inverse_deriv m i hx, inverse_deriv m i hx, vary_move m _ i hx]
  erw [(jet m i x).length_change (spacelike m i hx)]
  change -2 * (S.val _ * (point m i x).dL (jet m i x).radial +
      deriv S.val _ * (point m i x).L + 0 * _) / (point m i x).L ^ 3 =
    S.val _ * (-2 * (point m i x).dL (jet m i x).radial / (point m i x).L ^ 3) -
      2 * deriv S.val _ * (1 / (point m i x).L ^ 2)
  field_simp
  ring

/-- Multiplication by any real cylindrical test preserves the domain. -/
def mult {a : Jets I → ℝ} (h : Test (patch I) a) : Module.End ℂ (Domain I) where
  toFun p := ⟨fun y => (a y : ℂ) * p.val y, by
    obtain ⟨u, v, hu, hv, e⟩ := p.property
    refine ⟨_, _, h.mul hu, h.mul hv, fun y => ?_⟩
    beta_reduce
    rw [e, Complex.ofReal_mul, Complex.ofReal_mul]
    ring⟩
  map_add' p q := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' z p := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

def metric (m : Mass) (i : I) : Module.End ℂ (Domain I) := mult (regular_raised m unit i)

theorem mult_comm {a : Jets I → ℝ} (h : Test (patch I) a)
    {P : Vector (Index I)} (hp : Field (patch I) P) (p : Domain I) (y : (patch I).good) :
    (momentum hp (mult h p) - mult h (momentum hp p)).val y =
      -Complex.I * (δ P a y : ℂ) * p.val y := by
  obtain ⟨u, v, hu, hv, e⟩ := p.property
  have me : ∀ z : (patch I).good, (mult h p).val z =
      (((a z * u z : ℝ) : ℂ) + Complex.I * ((a z * v z : ℝ) : ℂ)) := by
    intro z
    change (a z : ℂ) * p.val z = _
    rw [e, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  change -Complex.I * (act hp (mult h p)).val y - (a y : ℂ) * (-Complex.I * (act hp p).val y) = _
  rw [act_at hp _ (h.mul hu) (h.mul hv) me y, act_at hp _ hu hv e y, e,
    h.δ_mul hu y.property, h.δ_mul hv y.property]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem metric_comm (m : Mass) (S : Profile) (i : I) (p : Domain I) (y : (patch I).good) :
    (D m S (metric m i p) - metric m i (D m S p)).val y =
      -Complex.I * ((S.val (y.val (label i)) * δ JetTest.radial (inverse m i) y -
        2 * deriv S.val (y.val (label i)) * inverse m i y : ℝ) : ℂ) * p.val y := by
  rw [← tensor_law m S i y.property]
  exact mult_comm (regular_raised m unit i) (regular_move m ⟨zero, S⟩).field p y

def one (I : Type) [Finite I] : Domain I :=
  ⟨fun _ => 1, _, _, .const 1, .const 0, by simp⟩

namespace Fields

variable {r : I → ℝ}

def metric (r : I → ℝ) (m : Mass) (i : I) : Module.End ℂ (State r) where
  toFun p := ⟨fun f => (inverse m i (observe r f) : ℂ) * p.val f, by
    obtain ⟨u, e⟩ := p.property
    exact ⟨EmbeddingAlgebra.metric m i u, by rw [← e]; rfl⟩⟩
  map_add' p q := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' z p := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

theorem metric_pull (r : I → ℝ) (m : Mass) (i : I) (p : Domain I) :
    metric r m i (pull r p) = pull r (EmbeddingAlgebra.metric m i p) := rfl

theorem metric_comm (m : Mass) (S : Profile) (i : I) (p : State r) (f : Config r) :
    (D r m S (metric r m i p) - metric r m i (D r m S p)).val f =
      -Complex.I * ((S.val (r i) * δ JetTest.radial (inverse m i) (observe r f) -
        2 * deriv S.val (r i) * inverse m i (observe r f) : ℝ) : ℂ) * p.val f := by
  obtain ⟨u, e⟩ := p.property
  rw [show p = pull r u from Subtype.ext e.symm, metric_pull, D_pull, D_pull, metric_pull,
    ← map_sub]
  have h := EmbeddingAlgebra.metric_comm m S i u (observe r f)
  rw [show (observe r f).val (label i) = r i from add_zero _] at h
  exact h

/-- Genuine smooth fields. The inequalities hold at every radius. -/
def exampleField (r : I → ℝ) (c : ℝ) (hc : 0 < c) : Config r :=
  ⟨slope c, Filter.Eventually.of_forall (fun _ _ b => (slope_smooth c b).contDiffAt),
    slope_good hc r 0⟩

/-- A normal-normal commutator on actual fields at the bifurcation sphere
varies with c even though V is unchanged throughout this family. -/
theorem hh_value (m : Mass) {c : ℝ} (hc : 0 < c) :
    let r : Unit → ℝ := fun _ => 0
    let ψ := pull r (coordinate (patch Unit) (atJet () true 0))
    (H r m unit (H r m linear ψ) - H r m linear (H r m unit ψ)).val (exampleField r c hc) =
      ((1 / (NullMetric.w m 0 * c) : ℝ) : ℂ) := by
  dsimp only
  rw [H_pull, H_pull, H_pull, H_pull, ← map_sub]
  exact value_at_origin m hc

/-- The obstruction survives restriction to true field configurations. -/
theorem no_fixed_shift (m : Mass) (S : Profile) :
    let r : Unit → ℝ := fun _ => 0
    let ψ := pull r (coordinate (patch Unit) (atJet () true 0))
    H r m unit (H r m linear ψ) - H r m linear (H r m unit ψ) ≠ Complex.I • D r m S ψ := by
  intro r ψ h
  obtain ⟨c, hc, ne⟩ := EmbeddingAlgebra.no_fixed_shift m S
  apply ne
  unfold ψ at h
  rw [H_pull, H_pull, H_pull, H_pull, D_pull, ← map_sub, ← map_smul] at h
  exact congrArg (fun p : State r => p.val (exampleField r c hc)) h

/-- A shift differentiates the metric, already on the constant test
at a regular bifurcation sphere. -/
theorem noncentral (m : Mass) :
    let r : Unit → ℝ := fun _ => 0
    let ψ := pull r (one Unit)
    D r m linear (metric r m () ψ) ≠ metric r m () (D r m linear ψ) := by
  intro r ψ e
  let f := exampleField r 1 one_pos
  have h := metric_comm m linear () ψ f
  rw [e, sub_self, Submodule.coe_zero, Pi.zero_apply] at h
  have nz : inverse m () (observe r f) ≠ 0 :=
    div_ne_zero one_ne_zero (pow_ne_zero _
      ((point m () _).length_pos (spacelike m () (observe r f).property)).ne')
  rw [show ψ.val f = 1 from rfl, show linear.val (r ()) = 0 from rfl,
    show deriv linear.val (r ()) = 1 from deriv_id _, zero_mul, zero_sub] at h
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero one_ne_zero) nz)))) one_ne_zero) h.symm

end Fields

#print axioms length_deriv
#print axioms tensor_law
#print axioms metric_comm
#print axioms Fields.metric_comm
#print axioms Fields.hh_value
#print axioms Fields.no_fixed_shift
#print axioms Fields.noncentral

end Schwarzschild.EmbeddingAlgebra
