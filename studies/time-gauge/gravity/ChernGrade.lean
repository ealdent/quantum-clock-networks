import ChernDerivative
import WeightProjection

/-! # A stable range of metric dilation weights

One endpoint contains only scalar-weighted volumes. This distinction
prevents contraction with the weight-zero connection observable from
creating a second independent weight-zero label. -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

def Low (a : L) := ∃ c : ℝ, c ≤ 1/2 ∧ c ≠ 0 ∧ Eigen a c
def Base (a : L) := Low a ∨ Top a
def Allowed (a : L) := Base a ∨ a = label

theorem base_of_zero {a : L} (h : ofLabel a = 0) : Base a :=
  Or.inl ⟨1/2,le_rfl,by norm_num,by simp [Eigen,h]⟩

theorem base_low {a : L} {c : ℝ} (e : Eigen a c) (h : c < 0) : Base a :=
  Or.inl ⟨c,by linarith,h.ne,e⟩

theorem Base.active {a : L} (ha : Base a) : Active a := by
  rcases ha with ⟨c,_,hn,e⟩ | h
  · exact ⟨c,hn,e⟩
  · exact ⟨3/2,by norm_num,h.eigen⟩

theorem Allowed.eigen {a : L} (ha : Allowed a) : ∃ c, Eigen a c := by
  rcases ha with h | rfl
  · obtain ⟨c,_,e⟩ := h.active
    exact ⟨c,e⟩
  · exact ⟨0,weight_zero⟩

theorem Allowed.shift (X : Vec R) {a : L} (ha : Allowed a) : Base ((tangent X).S a) := by
  rcases ha with (⟨c,hc,hn,e⟩ | h) | rfl
  · refine Or.inl ⟨c,hc,hn,?_⟩
    simpa only [sub_zero] using e.direction (tangent X) 0
      (fun z => by rw [dilation_tangent_bracket,zero_smul])
  · exact Or.inr (h.shift X)
  · exact base_of_zero (tangent_zero X)

theorem Allowed.structure_shift (N M : R) {a : L} (ha : Allowed a) : Base ((deform N M).S a) := by
  have d {b : L} {c : ℝ} (h : Eigen b c) : Eigen ((deform N M).S b) (c-1) :=
    h.direction _ 1 (fun z => by rw [dilation_deform_bracket,one_smul])
  rcases ha with (⟨c,hc,_,e⟩ | h) | rfl
  · exact base_low (d e) (by linarith)
  · exact Or.inl ⟨3/2-1,by norm_num,by norm_num,d h.eigen⟩
  · exact base_of_zero (deform_zero N M)

theorem base_of_pair_zero (N : R) {a b : L} (h : pairAt N (ofLabel a) (ofLabel b) = 0) :
    Base (γ N a b) := base_of_zero ((pairAt_label N a b).symm.trans h)

theorem Allowed.contract (N : R) {a b : L} (ha : Allowed a) (hb : Allowed b) :
    Base (γ N a b) := by
  rcases ha with (⟨c,hc,hn,e⟩ | h) | rfl <;>
    rcases hb with (⟨d,hd,hm,f⟩ | k) | rfl
  · exact base_low (e.contract N f) (by linarith)
  · exact Or.inl ⟨c+3/2-3/2,by linarith,by intro eq; apply hn; linarith,e.contract N k.eigen⟩
  · exact base_low (e.contract N weight_zero) (by linarith)
  · exact Or.inl ⟨3/2+d-3/2,by linarith,by intro eq; apply hm; linarith,h.eigen.contract N f⟩
  · exact Or.inr (h.contract N k)
  · exact base_of_pair_zero N ((HJ.sym N _ _).trans (top_zero N h))
  · exact base_low (weight_zero.contract N f) (by linarith)
  · exact base_of_pair_zero N (top_zero N k)
  · exact base_low (weight_zero.contract N weight_zero) (by norm_num)

#print axioms Base.active
#print axioms Allowed.eigen
#print axioms Allowed.shift
#print axioms Allowed.structure_shift
#print axioms Allowed.contract
end ADM.Quantum.Chern
