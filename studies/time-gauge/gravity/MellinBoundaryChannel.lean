import MellinBoundaryBase
import Mathlib.Topology.ContinuousMap.Star

/-! # Scalar linear polynomials with complex spatial smearings

This is the one-particle estimate used for the leading Mellin insertion.
It passes from a limit of smooth complex coefficients to the Gaussian
Hilbert norm, without any measure on individual smooth scalar fields. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Filter
open scoped Topology

/-- Real linear fields and their finite complex superpositions. -/
inductive Channel : P → C(Point,ℂ) → Prop where
  | zero : Channel 0 0
  | real (f : R) : Channel (HalfFock.field f) (asComplex f)
  | add {p q A B} : Channel p A → Channel q B → Channel (p+q) (A+B)
  | smul (c : ℂ) {p A} : Channel p A → Channel (c • p) (c • A)

namespace Channel
variable {p q : P} {A B : C(Point,ℂ)}

theorem sum {ι : Type*} (s : Finset ι) (p : ι → P) (A : ι → C(Point,ℂ))
    (h : ∀ i, Channel (p i) (A i)) : Channel (∑ i ∈ s, p i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Channel.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

theorem real_inner (hp : Channel p A) (f : R) :
    ⟪embed (HalfFock.field f), embed p⟫_ℂ = mean (asComplex f * A) := by
  induction hp with
  | zero => rw [map_zero,inner_zero_right,mul_zero,map_zero]
  | real g =>
    have e : asComplex f * asComplex g = asComplex (f*g) := by
      apply ContinuousMap.ext
      intro x
      rw [ContinuousMap.mul_apply,asComplex_apply,asComplex_apply,asComplex_apply,
        map_mul,Complex.ofReal_mul]
    rw [e,mean_real,HalfFock.embed_field]
  | add _ _ a b => rw [map_add,inner_add_right,a,b,mul_add,map_add]
  | smul c _ ih => rw [map_smul,inner_smul_right,ih,mul_smul_comm,map_smul,smul_eq_mul]

theorem pairing (hp : Channel p A) (hq : Channel q B) :
    ⟪embed p,embed q⟫_ℂ = mean (star A * B) := by
  induction hp with
  | zero => rw [map_zero,inner_zero_left,star_zero,zero_mul,map_zero]
  | real f =>
    have e : star (asComplex f) = asComplex f := by
      apply ContinuousMap.ext
      intro x
      rw [ContinuousMap.star_apply,asComplex_apply,Complex.star_def,Complex.conj_ofReal]
    rw [e,hq.real_inner]
  | add _ _ a b => rw [map_add,inner_add_left,a,b,star_add,add_mul,map_add]
  | smul c _ ih =>
    rw [map_smul,inner_smul_left,ih,star_smul,Complex.star_def,smul_mul_assoc,
      map_smul,smul_eq_mul]

theorem sub (hp : Channel p A) (hq : Channel q B) : Channel (p-q) (A-B) := by
  have e : (-1:ℂ) • B = -B := by
    apply ContinuousMap.ext
    intro x
    simp [smul_eq_mul]
  simpa only [e,neg_one_smul,sub_eq_add_neg] using hp.add (hq.smul (-1))

theorem strong {ι : Type*} {l : Filter ι} {q : ι → P} {B : ι → C(Point,ℂ)}
    (hp : Channel p A) (hq : ∀ i, Channel (q i) (B i)) (hB : Tendsto B l (𝓝 A)) :
    Tendsto (fun i => embed (q i)) l (𝓝 (embed p)) := by
  have h := hB.sub (tendsto_const_nhds (x := A))
  have hs : Continuous (star : C(Point,ℂ) → C(Point,ℂ)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.star
  have hstar : Tendsto (fun i => star (B i - A)) l (𝓝 (star (A-A))) :=
    (hs.tendsto _).comp h
  have hl := (mean.continuous.tendsto _).comp (hstar.mul h)
  have hsq : Tendsto (fun i => ‖embed (q i) - embed p‖ ^ 2) l (𝓝 0) := by
    simp only [Function.comp_def,sub_self,mul_zero,map_zero] at hl
    refine (show Tendsto _ _ (𝓝 (0:ℝ)) from Complex.continuous_re.continuousAt.tendsto.comp
      hl).congr' (Eventually.of_forall fun i => ?_)
    rw [Function.comp_apply,← ((hq i).sub hp).pairing ((hq i).sub hp),map_sub]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

#print axioms pairing
#print axioms strong
end Channel
end ADM.Quantum.Response.Mellin
