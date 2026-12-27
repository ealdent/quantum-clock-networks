import Frontiers.path_capacity.extensions.QubitOptimum

/-! Repeated labels can split endpoint probabilities. They cannot add
a third physical state to a qubit optimum at positive cost up to π/2. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section
variable {L : ℝ} {n : ℕ} (R : Ensemble (n+1) (Fin 2))

def endpoints (L : ℝ) : Prop := ∀ i, place R i = 0 ∨ place R i = L

def leftMass (p : Fin (n+1) → ℝ) :=
  ∑ i, if place R i = 0 then p i else 0

theorem initial (h : endpoints R L) (l : cost R ≤ L) (i : Fin (n+1)) :
    angle R 0 i = place R i := by
  induction i using Fin.induction with
  | zero => rw [first,zero_arc]
  | succ i ih =>
    rcases h i.castSucc with k|k
    · have e := same_place R 0 i.castSucc ((first R).trans k.symm)
      rw [step,k,zero_add,angle,e,angle]
    · have e : place R i.succ = place R i.castSucc := by
        have a : 0 ≤ angle R i.castSucc i.succ := arccos_nonneg _
        linarith [(in_range R l i.succ).2,step R i]
      rw [angle,same_place R _ _ e,e,← ih,angle]

theorem aligned (h : endpoints R L) (l : cost R ≤ L) (i j : Fin (n+1)) :
    cos (turn L (place R i) - turn L (place R j)) = cos (2 * angle R i j) := by
  rcases h i with a|a
  · have e : angle R i j = place R j := by
      rw [← initial R h l j,angle,same_place R i 0 (a.trans (first R).symm),angle]
    rw [e,a,show turn L 0 - turn L (place R j) = -(2 * place R j) by unfold turn; ring,
      Real.cos_neg]
  rcases h j with b|b
  · have e : angle R i j = place R i := by
      rw [commute,← initial R h l i,angle,same_place R j 0 (b.trans (first R).symm),angle]
    rw [e,b,show turn L (place R i) - turn L 0 = 2 * place R i by unfold turn;ring]
  rw [(arc_zero_iff R i j).mpr (same_place R _ _ (a.trans b.symm)),a,b,sub_self,mul_zero]

variable {p : Fin (n+1) → ℝ} (sp : ∑ i, p i = 1)
include sp

theorem exactly (h : endpoints R L) (l : cost R ≤ L) :
    (C R p L)^2 + (S R p L)^2 = 2 * meanFidelity R p - 1 := by
  unfold C S
  rw [← combine,← mean_cosine R sp]
  exact congrArg (pairs p) (funext fun i => funext fun j => aligned R h l i j)

theorem cos_sum (h : endpoints R L) : C R p L = cos L := by
  have v (i : Fin (n+1)) : cos (turn L (place R i)) = cos L := by
    rcases h i with e|e
    · simp [e,turn]
    · rw [e,turn,show 2*L-L=L by ring]
  simp only [C,v,← Finset.sum_mul,sp,one_mul]

theorem sin_sum (h : endpoints R L) : S R p L = (1-2*leftMass R p)*sin L := by
  have v (i : Fin (n+1)) :
      p i * sin (turn L (place R i)) = (p i - 2*(if place R i = 0 then p i else 0))*sin L := by
    by_cases e : place R i = 0
    · rw [if_pos e,e,turn,mul_zero,zero_sub,Real.sin_neg]
      ring
    · rw [if_neg e,(h i).resolve_left e,turn,show 2*L-L=L by ring,mul_zero,sub_zero]
  simp only [S,v,← Finset.sum_mul,Finset.sum_sub_distrib,sp,← Finset.mul_sum,leftMass]

end
end PathQubit
