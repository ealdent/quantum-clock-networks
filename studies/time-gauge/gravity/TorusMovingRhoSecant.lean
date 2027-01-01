import TorusMovingRhoEstimate

/-! # First differences and small first-order remainders

The secant product rule uses one multiplier at each endpoint. A factor
vanishing at the chart centre makes the corresponding bound arbitrarily
small, while the Lipschitz bound stays on a fixed neighbourhood. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Rho

variable {s : ℝ} {F H : Input → Input → R} {A B : Input → R}

/-- An arbitrarily small coefficient in front of the H¹ displacement. -/
def Small (s : ℝ) (F : Input → Input → R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S ∈ 𝓝 (center s), ∀ d ∈ S, ∀ z ∈ S,
    L (F d z) ≤ ε * H1 (X d z)

namespace Small

theorem congrOn (hf : Small s F) {U : Set Input} (hu : U ∈ 𝓝 (center s))
    (he : ∀ d ∈ U, ∀ z ∈ U, H d z = F d z) : Small s H := by
  intro ε hε
  obtain ⟨S,hS,hb⟩ := hf ε hε
  refine ⟨S ∩ U,inter_mem hS hu,?_⟩
  intro d hd z hz
  rw [he d hd.2 z hz.2]
  exact hb d hd.1 z hz.1

theorem congr (hf : Small s F) (he : ∀ d z, H d z = F d z) : Small s H :=
  hf.congrOn univ_mem fun d _ z _ => he d z

theorem add (hf : Small s F) (hh : Small s H) :
    Small s (fun d z => F d z + H d z) := by
  intro ε hε
  obtain ⟨S,hS,hb⟩ := hf (ε/2) (by positivity)
  obtain ⟨T,hT,hc⟩ := hh (ε/2) (by positivity)
  refine ⟨S ∩ T,inter_mem hS hT,?_⟩
  intro d hd z hz
  exact (L_add _ _).trans ((add_le_add (hb d hd.1 z hz.1) (hc d hd.2 z hz.2)).trans_eq
    (by ring))

theorem sub (hf : Small s F) (hh : Small s H) :
    Small s (fun d z => F d z - H d z) := by
  have hn : Small s (fun d z => -H d z) := by
    intro ε hε
    obtain ⟨T,hT,hc⟩ := hh ε hε
    refine ⟨T,hT,fun d hd z hz => (L_mono ?_).trans (hc d hd z hz)⟩
    intro x
    rw [map_neg,abs_neg]
  simp only [sub_eq_add_neg]
  exact hf.add hn

theorem sum {f : I → Input → Input → R} (h : ∀ i, Small s (f i)) :
    Small s (fun d z => ∑ i, f i d z) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

theorem mul {a : Input → Input → R} (hf : Small s F) (ha : Coef s a) :
    Small s (fun d z => a d z * F d z) := by
  intro ε hε
  obtain ⟨K,hK,S,hS,hb⟩ := ha
  obtain ⟨T,hT,hc⟩ := hf (ε/K) (by positivity)
  refine ⟨S ∩ T,inter_mem hS hT,?_⟩
  intro d hd z hz
  exact (L_mul (hb d hd.1 z hz.1).1 _).trans
    ((mul_le_mul_of_nonneg_left (hc d hd.2 z hz.2) hK.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hK.ne']))

#print axioms congrOn
#print axioms congr
#print axioms add
#print axioms sub
#print axioms sum
#print axioms mul
end Small

theorem Est.small_left (hf : Est s H1 F) (ha : JointAt (center s) A)
    (hz : A (center s) = 0) : Small s (fun d z => A d * F d z) := by
  intro ε hε
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  have hs := field_small ha hz (by positivity : 0 < ε/K)
  refine ⟨_,inter_mem hS hs,?_⟩
  intro d hd z hz
  exact (L_mul hd.2 _).trans ((mul_le_mul_of_nonneg_left (hb d hd.1 z hz.1).1
    (by positivity : 0 ≤ ε/K)).trans_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']))

theorem Est.small_right (hf : Est s H1 F) (ha : JointAt (center s) A)
    (hz : A (center s) = 0) : Small s (fun d z => A z * F d z) := by
  intro ε hε
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  have hs := field_small ha hz (by positivity : 0 < ε/K)
  refine ⟨_,inter_mem hS hs,?_⟩
  intro d hd z hz
  exact (L_mul hz.2 _).trans ((mul_le_mul_of_nonneg_left (hb d hd.1 z hz.1).1
    (by positivity : 0 ≤ ε/K)).trans_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']))

/-- An analytic field whose increment has first-order size and first-order
Lipschitz control at fixed displacement. -/
structure Sec (s : ℝ) (A : Input → R) : Prop where
  joint : JointAt (center s) A
  est : Est s H1 (fun d z => A d - A z)

namespace Sec

theorem add (ha : Sec s A) (hb : Sec s B) : Sec s (fun d => A d + B d) :=
  ⟨ha.joint.add hb.joint,(ha.est.add hb.est).congr fun _ _ => add_sub_add_comm _ _ _ _⟩

theorem neg (ha : Sec s A) : Sec s (fun d => -A d) :=
  ⟨ha.joint.neg,ha.est.neg.congr fun _ _ => by abel⟩

theorem sub (ha : Sec s A) (hb : Sec s B) : Sec s (fun d => A d - B d) := by
  simp only [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {f : I → Input → R} (h : ∀ i, Sec s (f i)) :
    Sec s (fun d => ∑ i, f i d) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

theorem mul (ha : Sec s A) (hb : Sec s B) : Sec s (fun d => A d * B d) := by
  refine ⟨ha.joint.mul hb.joint,?_⟩
  exact ((ha.est.mul (Coef.left hb.joint)).add
    (hb.est.mul (Coef.right ha.joint))).congr fun _ _ => by ring

theorem half_const (s : ℝ) : Sec s (fun _ => half R) := by
  have hj : JointAt (center s) (fun _ => half R) := by
    intro x
    exact analyticAt_const
  refine ⟨hj,(Est.fixed (f := fun _ => 0) (N := H1) (s := s) ?_).congr
    fun _ _ => sub_self _⟩
  intro Y
  rw [show L 0 = 0 by simp [L]]
  exact h1 Y

#print axioms add
#print axioms neg
#print axioms sub
#print axioms sum
#print axioms mul
#print axioms half_const
end Sec

/-- A quadratic expression in the small fields. -/
structure Quad (s : ℝ) (A : Input → R) : Prop extends Sec s A where
  zero : A (center s) = 0
  small : Small s (fun d z => A d - A z)

theorem Sec.quad (ha : Sec s A) (hb : Sec s B)
    (hz : A (center s) = 0) (hw : B (center s) = 0) :
    Quad s (fun d => A d * B d) := by
  refine ⟨ha.mul hb,by rw [hz,zero_mul],?_⟩
  exact ((ha.est.small_left hb.joint hw).add
    (hb.est.small_right ha.joint hz)).congr fun _ _ => by ring

namespace Quad

theorem mul (hb : Quad s B) (ha : Sec s A) : Quad s (fun d => A d * B d) := by
  refine ⟨ha.mul hb.toSec,by rw [hb.zero,mul_zero],?_⟩
  exact ((ha.est.small_left hb.joint hb.zero).add
    (hb.small.mul (Coef.right ha.joint))).congr fun _ _ => by ring

theorem add (ha : Quad s A) (hb : Quad s B) : Quad s (fun d => A d + B d) :=
  ⟨ha.toSec.add hb.toSec,by rw [ha.zero,hb.zero,add_zero],
    (ha.small.add hb.small).congr fun _ _ => add_sub_add_comm _ _ _ _⟩

theorem sub (ha : Quad s A) (hb : Quad s B) : Quad s (fun d => A d - B d) :=
  ⟨ha.toSec.sub hb.toSec,by rw [ha.zero,hb.zero,sub_zero],
    (ha.small.sub hb.small).congr fun _ _ => by abel⟩

theorem sum {f : I → Input → R} (h : ∀ i, Quad s (f i)) :
    Quad s (fun d => ∑ i, f i d) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

#print axioms mul
#print axioms add
#print axioms sub
#print axioms sum
end Quad

#print axioms Est.small_left
#print axioms Est.small_right
#print axioms Sec.quad
end Rho
end ADM.Quantum.Motion.Moving
