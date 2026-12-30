import TorusMovingRhoBase

/-! # Estimates with the free displacement fixed

A coefficient can depend on both endpoints. Its change is measured in
the strong chart norm. For the field it multiplies, we retain the same
Sobolev norm of the displacement on the diagonal and across two pairs. -/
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

variable {s : ℝ} {N P : Tensor R → ℝ} {F H A : Input → Input → R}

def step (d z d' z' : Input) := ‖d - d'‖ + ‖z - z'‖

theorem step_nonneg (d z d' z' : Input) : 0 ≤ step d z d' z' :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The first bound is a size estimate. The second is a finite difference
of the same order, for two pairs with one common displacement. -/
def Est (s : ℝ) (N : Tensor R → ℝ) (F : Input → Input → R) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 (center s), ∀ d ∈ S, ∀ z ∈ S,
    L (F d z) ≤ C * N (X d z) ∧
    ∀ d' ∈ S, ∀ z' ∈ S, X d z = X d' z' →
      L (F d z - F d' z') ≤ C * step d z d' z' * N (X d z)

/-- Uniform control of a multiplier, without any equal-displacement condition. -/
def Coef (s : ℝ) (A : Input → Input → R) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 (center s), ∀ d ∈ S, ∀ z ∈ S,
    (∀ x, |eval x (A d z)| ≤ C) ∧
    ∀ d' ∈ S, ∀ z' ∈ S, ∀ x, |eval x (A d z - A d' z')| ≤ C * step d z d' z'

theorem field_bounds {B : Input → R} (h : JointAt (center s) B) :
    ∃ C : ℝ, 0 < C ∧ ∃ S ∈ 𝓝 (center s), ∀ d ∈ S,
      (∀ x, |eval x (B d)| ≤ C) ∧
      ∀ z ∈ S, ∀ x, |eval x (B d - B z)| ≤ C * ‖d - z‖ := by
  obtain ⟨K,hK,hL⟩ := field_lip h
  rw [nhds_prod_eq] at hL
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hL
  obtain ⟨B₀,hB₀⟩ := LatticeShear.fixed_bound (B (center s))
  have hsmall : ∀ᶠ d in 𝓝 (center s), K * ‖d - center s‖ < 1 :=
    (show Continuous (fun d : Input => K * ‖d - center s‖) by fun_prop).continuousAt.eventually
      (p := fun x => x < 1) (gt_mem_nhds (by simp))
  refine ⟨max K (1+B₀),lt_max_of_lt_left hK,_,
    inter_mem (inter_mem hU hV) hsmall,?_⟩
  intro d hd
  constructor
  · intro x
    have he : |eval x (B d - B (center s))| ≤ K * ‖d - center s‖ :=
      hUV (a := (d,center s)) ⟨hd.1.1,mem_of_mem_nhds hV⟩ x
    rw [← sub_add_cancel (B d) (B (center s)),map_add]
    exact (abs_add_le _ _).trans ((add_le_add (he.trans (le_of_lt hd.2)) (hB₀ x)).trans
      (le_max_right _ _))
  · intro z hz x
    have he : |eval x (B d - B z)| ≤ K * ‖d - z‖ :=
      hUV (a := (d,z)) ⟨hd.1.1,hz.1.2⟩ x
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem Coef.left {B : Input → R} (h : JointAt (center s) B) :
    Coef s (fun d _ => B d) := by
  obtain ⟨K,hK,S,hS,hb⟩ := field_bounds h
  exact ⟨K,hK,S,hS,fun d hd _ _ => ⟨(hb d hd).1,fun d' hd' _ _ x =>
    ((hb d hd).2 d' hd' x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg _)) hK.le)⟩⟩

theorem Coef.right {B : Input → R} (h : JointAt (center s) B) :
    Coef s (fun _ z => B z) := by
  obtain ⟨K,hK,S,hS,hb⟩ := field_bounds h
  exact ⟨K,hK,S,hS,fun _ _ z hz => ⟨(hb z hz).1,fun _ _ z' hz' x =>
    ((hb z hz).2 z' hz' x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg _)) hK.le)⟩⟩

namespace Est

theorem congrOn (hf : Est s N F) {U : Set Input} (hu : U ∈ 𝓝 (center s))
    (he : ∀ d ∈ U, ∀ z ∈ U, H d z = F d z) : Est s N H := by
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  refine ⟨K,hK,S ∩ U,inter_mem hS hu,?_⟩
  intro d hd z hz
  rw [he d hd.2 z hz.2]
  refine ⟨(hb d hd.1 z hz.1).1,?_⟩
  intro d' hd' z' hz' e
  rw [he d' hd'.2 z' hz'.2]
  exact (hb d hd.1 z hz.1).2 d' hd'.1 z' hz'.1 e

theorem congr (hf : Est s N F) (he : ∀ d z, H d z = F d z) : Est s N H :=
  hf.congrOn univ_mem fun d _ z _ => he d z

theorem fixed {f : Tensor R → R} (hn : ∀ A, L (f A) ≤ N A) :
    Est s N (fun d z => f (X d z)) := by
  refine ⟨1,one_pos,Set.univ,univ_mem,fun d _ z _ =>
    ⟨by simpa only [one_mul] using hn (X d z),?_⟩⟩
  intro d' _ z' _ e
  have h : 0 ≤ N (X d z) := (L_nonneg _).trans (hn _)
  dsimp only
  rw [← e,sub_self,show L 0 = 0 by simp [L],one_mul]
  exact mul_nonneg (step_nonneg _ _ _ _) h

theorem mono (hf : Est s N F) (h : ∀ A, N A ≤ P A) : Est s P F := by
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  refine ⟨K,hK,S,hS,fun d hd z hz => ⟨((hb d hd z hz).1.trans
    (mul_le_mul_of_nonneg_left (h _) hK.le)),?_⟩⟩
  intro d' hd' z' hz' e
  exact ((hb d hd z hz).2 d' hd' z' hz' e).trans
    (mul_le_mul_of_nonneg_left (h _) (mul_nonneg hK.le (step_nonneg _ _ _ _)))

theorem add (hf : Est s N F) (hh : Est s N H) :
    Est s N (fun d z => F d z + H d z) := by
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  obtain ⟨D,hD,T,hT,hc⟩ := hh
  refine ⟨K+D,add_pos hK hD,S ∩ T,inter_mem hS hT,?_⟩
  intro d hd z hz
  have a := hb d hd.1 z hz.1
  have b := hc d hd.2 z hz.2
  constructor
  · rw [add_mul]
    exact (L_add _ _).trans (add_le_add a.1 b.1)
  · intro d' hd' z' hz' e
    rw [add_sub_add_comm,add_mul,add_mul]
    exact (L_add _ _).trans (add_le_add
      (a.2 d' hd'.1 z' hz'.1 e) (b.2 d' hd'.2 z' hz'.2 e))

theorem neg (hf : Est s N F) : Est s N (fun d z => -F d z) := by
  have hn (f : R) : L (-f) ≤ L f :=
    L_mono fun _ => by rw [map_neg,abs_neg]
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  refine ⟨K,hK,S,hS,fun d hd z hz => ⟨(hn _).trans (hb d hd z hz).1,?_⟩⟩
  intro d' hd' z' hz' e
  rw [show -F d z - -F d' z' = -(F d z - F d' z') by abel]
  exact (hn _).trans ((hb d hd z hz).2 d' hd' z' hz' e)

theorem sub (hf : Est s N F) (hh : Est s N H) :
    Est s N (fun d z => F d z - H d z) := by
  simp only [sub_eq_add_neg]
  exact hf.add hh.neg

theorem sum {f : I → Input → Input → R} (h : ∀ i, Est s N (f i)) :
    Est s N (fun d z => ∑ i, f i d z) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

theorem mul (hf : Est s N F) (ha : Coef s A) :
    Est s N (fun d z => A d z * F d z) := by
  obtain ⟨K,hK,S,hS,hb⟩ := hf
  obtain ⟨D,hD,T,hT,hc⟩ := ha
  refine ⟨2*(D*K),by positivity,S ∩ T,inter_mem hS hT,?_⟩
  intro d hd z hz
  have a := hb d hd.1 z hz.1
  have b := hc d hd.2 z hz.2
  constructor
  · have hk := (L_mul b.1 _).trans (mul_le_mul_of_nonneg_left a.1 hD.le)
    rw [mul_assoc (2:ℝ),mul_assoc D,two_mul]
    exact hk.trans (le_add_of_nonneg_right ((L_nonneg _).trans hk))
  · intro d' hd' z' hz' e
    have bd := b.2 d' hd'.2 z' hz'.2
    have ad := a.2 d' hd'.1 z' hz'.1 e
    have an := (hb d' hd'.1 z' hz'.1).1
    rw [← e] at an
    rw [show A d z * F d z - A d' z' * F d' z' =
        A d z * (F d z - F d' z') + (A d z - A d' z') * F d' z' by ring]
    exact (L_add _ _).trans ((add_le_add
      ((L_mul b.1 _).trans (mul_le_mul_of_nonneg_left ad hD.le))
      ((L_mul bd _).trans (mul_le_mul_of_nonneg_left an
        (mul_nonneg hD.le (step_nonneg _ _ _ _))))).trans_eq (by ring))

#print axioms congrOn
#print axioms congr
#print axioms fixed
#print axioms mono
#print axioms add
#print axioms neg
#print axioms sub
#print axioms sum
#print axioms mul
end Est

#print axioms step_nonneg
#print axioms field_bounds
#print axioms Coef.left
#print axioms Coef.right
end Rho
end ADM.Quantum.Motion.Moving
