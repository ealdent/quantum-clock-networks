import SlicePairBase

/-! # Isolating the remaining two readings in a finite matrix identity -/
noncomputable section
namespace ADM.Slice.LaunchPair
open Pair
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 970000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : ι → Op E} {a b : ι}

def Isolated (P : ι → Op E) (a b : ι) : Prop :=
  ∀ k, k ≠ a → k ≠ b → P a * P k = 0 ∧ P b * P k = 0 ∧
    P k * P a = 0 ∧ P k * P b = 0

omit [Fintype ι] in
theorem Isolated.symm (hi : Isolated P a b) : Isolated P b a := by
  intro k hb ha
  obtain ⟨ha',hb',hka,hkb⟩ := hi k ha hb
  exact ⟨hb',ha',hkb,hka⟩

private theorem two {M : Type} [AddCommMonoid M] (hab : a ≠ b) (f : ι → M)
    (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k, f k = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset ι))
    (fun k _ hn => hf k (fun h => hn (by simp [h])) (fun h => hn (by simp [h])))]
  rw [Finset.sum_pair hab]

theorem row (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b) :
    P a * P a + P a * P b = P a := by
  rw [← two hab (fun k => P a * P k) (fun k ha hb => (hi k ha hb).1),
    ← Finset.mul_sum,ht,mul_one]

theorem column (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b) :
    P a * P a + P b * P a = P a := by
  rw [← two hab (fun k => P k * P a) (fun k ha hb => (hi k ha hb).2.2.1),
    ← Finset.sum_mul,ht,one_mul]

theorem defect (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b) :
    P a - P a * P a = P a * P b := by
  exact sub_eq_of_eq_add' (row ht hab hi).symm

theorem commute (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b) :
    P a * P b = P b * P a :=
  add_left_cancel ((row ht hab hi).trans (column ht hab hi).symm)

/-- Left multiplication by the pair block removes every other outer index. -/
theorem cut (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b) (w : ι → E) :
    (P a + P b) (∑ i, P i (w i)) = P a (w a) + P b (w b) := by
  rw [map_sum,two hab (fun i => (P a + P b) (P i (w i))) ?_]
  · have ha : (P a + P b) * P a = P a := by rw [add_mul,column ht hab hi]
    have hb : (P a + P b) * P b = P b := by
      rw [add_mul,add_comm,column ht hab.symm hi.symm]
    rw [← ContinuousLinearMap.mul_apply,ha,← ContinuousLinearMap.mul_apply,hb]
  · intro k ha hb
    obtain ⟨h₁,h₂,_⟩ := hi k ha hb
    change (P a + P b) (P k (w k)) = 0
    rw [← ContinuousLinearMap.mul_apply,add_mul,h₁,h₂,zero_add,ContinuousLinearMap.zero_apply]

private theorem inside (hab : a ≠ b) (hi : Isolated P a b) (w : ι → ℂ) (v : E) :
    P a (∑ j, w j • P j v) = w a • ((P a * P a) v) + w b • ((P a * P b) v) := by
  rw [map_sum]
  simp only [map_smul,← ContinuousLinearMap.mul_apply]
  refine two hab _ fun k ha hb => ?_
  rw [(hi k ha hb).1,ContinuousLinearMap.zero_apply,smul_zero]

/-- The weights need not be symmetric in their outer and inner indices. -/
theorem isolate (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b)
    (z : ι → ι → ℂ) (v : E)
    (h : ∑ i, ∑ j, z i j • ((P i * P j) v) = ∑ i, z i i • (P i v)) :
    (z a a - z a b - z b a + z b b) • ((P a - P a * P a) v) = 0 := by
  have hc : P a (∑ j, z a j • P j v) + P b (∑ j, z b j • P j v) =
      P a (z a a • v) + P b (z b b • v) := by
    rw [← cut ht hab hi (fun i => ∑ j, z i j • P j v),
      ← cut ht hab hi (fun i => z i i • v)]
    apply congrArg (P a + P b)
    simpa only [map_sum,map_smul,ContinuousLinearMap.mul_apply] using h
  rw [inside hab hi,inside hab.symm hi.symm,map_smul,map_smul] at hc
  have ha : P a * P a = P a - P a * P b :=
    eq_sub_of_add_eq (row ht hab hi)
  have hb : P b * P b = P b - P a * P b :=
    eq_sub_of_add_eq (column ht hab.symm hi.symm)
  rw [defect ht hab hi]
  rw [ha,hb,← commute ht hab hi,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,smul_sub,smul_sub] at hc
  simp only [add_smul,sub_smul]
  exact Eq.trans (by abel) (sub_eq_zero.mpr hc.symm)

theorem cross_zero (ht : ∑ i, P i = 1) (hab : a ≠ b) (hi : Isolated P a b)
    (z : ι → ι → ℂ) (v : E)
    (h : ∑ i, ∑ j, z i j • ((P i * P j) v) = ∑ i, z i i • (P i v))
    (hz : z a a - z a b - z b a + z b b ≠ 0) : (P a * P b) v = 0 := by
  have h₁ := isolate ht hab hi z v h
  rw [defect ht hab hi] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left hz

#print axioms cross_zero
#print axioms defect
#print axioms commute
#print axioms cut
#print axioms isolate
end ADM.Slice.LaunchPair
