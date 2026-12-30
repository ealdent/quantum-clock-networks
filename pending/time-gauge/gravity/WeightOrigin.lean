import WeightFilter
import WeightCount
import WeightLabels

/-! # The constant term descends to actual functions on metrics and fields

Every polynomial identity in the selected atoms is homogeneous by
number of integrated factors. The total dilation weight alone would
not suffice, since opposite weights can cancel. -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ Wheeler.Poly Wheeler.Calculus.Insertion
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 190000

private def labelWeight (a : L) : ℝ := by
  classical
  exact if h : Odd a then h.nonzero.choose else 1

private theorem weight_spec {a : L} (h : Odd a) :
    labelWeight a ≠ 0 ∧ Eigen a (labelWeight a) := by
  simp only [labelWeight,dif_pos h]
  exact h.nonzero.choose_spec

theorem iter_label (a : L) (n : ℕ) :
    ofLabel (metricDilation.S^[n] a) = scaleAt^[n] (ofLabel a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← scaleAt_label,ih]

theorem Eigen.power {a : L} {c : ℝ} (h : Eigen a c) (n : ℕ) (z : Q) :
    region.calculus.value z (metricDilation.S^[n] a) = c^n * region.calculus.value z a := by
  have e : ofLabel (metricDilation.S^[n] a) = c^n • ofLabel a := by
    rw [iter_label]
    induction n with
    | zero => rw [Function.iterate_zero_apply,pow_zero,one_smul]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_smul,show scaleAt (ofLabel a) = _ from h,
        smul_smul,pow_succ]
  exact congrFun (congrArg Subtype.val e) z

theorem powers_vanish {p : Poly L} (h : ∀ z, ev (region.calculus.value z) p = 0)
    (z : Q) (k : ℕ) :
    ev (region.calculus.value z)
      (freeze (region.calculus.value z ∘ metricDilation.S^[k+1]) p) = 0 := by
  have r : Relation region.calculus (metricDilation.S^[k]) p := by
    induction k with
    | zero => exact base h
    | succ k ih =>
      rw [Function.iterate_succ']
      exact ih.compose region.locality metricDilation
  rw [Function.iterate_succ']
  exact r.evaluate metricDilation z

theorem freeze_identity (v : L → ℝ) (p : Poly L) :
    ev v (Poly.delta id p) = ev v (freeze v p) := by
  induction p with
  | lit | atom => rfl
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [delta_add,delta_mul,ev_add,ev_mul,freeze_add,freeze_mul,hf,hg]

theorem degree_preserves (p : Poly L) (hp : Uses Odd p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) :
    ev (region.calculus.value z) (Poly.delta id p) = 0 := by
  have w : Uses (fun i => labelWeight i ≠ 0) p :=
    hp.weaken (fun _ hi => (weight_spec hi).1)
  obtain ⟨l,hl,hw⟩ := w.finite_weights labelWeight
  rw [freeze_identity]
  refine eliminate _ labelWeight _ l hl (hw.weaken fun _ e => Or.inr e) ?_
  intro k
  refine (frozen_agree _ ?_).trans (powers_vanish h z k)
  exact hp.weaken (fun _ ha => ((weight_spec ha).2.power (k+1) z).symm)

theorem homogeneous {p : Poly L} (hp : Uses Odd p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) (c : ℝ) :
    ev (fun a => c * region.calculus.value z a) p = 0 :=
  zero_scaled degree_preserves p hp h z c

theorem origin {p : Poly L} (hp : Uses Odd p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) :
    ev (fun _ => 0) p = 0 := by
  simpa only [zero_mul] using homogeneous hp h (flat 0) 0

theorem origin_eq {p q : Poly L} (hp : Uses Odd p) (hq : Uses Odd q)
    (h : ∀ z, ev (region.calculus.value z) p = ev (region.calculus.value z) q) :
    ev (fun _ => 0) p = ev (fun _ => 0) q := by
  have e := origin (p := .add p (.mul (.lit (-1)) q)) ⟨hp,trivial,hq⟩
    (by intro z; simp [h z])
  simpa [← sub_eq_add_neg,sub_eq_zero] using e

#print axioms iter_label
#print axioms Eigen.power
#print axioms powers_vanish
#print axioms degree_preserves
#print axioms homogeneous
#print axioms origin
#print axioms origin_eq
end ADM.Quantum.Weight
