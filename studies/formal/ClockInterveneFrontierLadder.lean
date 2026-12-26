import Formal.ClockInterveneFrontierOrdering

/-! Compute all multiplicities on equal-step ladders by counting the integer interval of possible clock indices. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def step (a : ℕ) (i : Fin a) : ℝ := i.val
def ladder (a b : ℕ) : Cell a b → ℝ := sumLaw (step a) (step b)
variable {a b : ℕ}

theorem increasing (a : ℕ) : StrictMono (step a) := by
  intro i j p
  unfold step
  exact Nat.cast_lt.mpr p

theorem diagonal_iff (s : ℕ) (x : Cell a b) :
    x ∈ band (ladder a b) s ↔ x.1.val + x.2.val = s := by
  rw [mem,ladder,sumLaw,step,step]
  norm_cast

theorem numbered (a b s : ℕ) :
    (band (ladder a b) s).card = min (s+1) a - (s+1-b) := by
  rw [← Nat.card_Ico]
  apply card_bij (fun (x : Cell a b) _ => x.1.val)
  · intro x u
    have r := (diagonal_iff _ _).mp u
    rw [mem_Ico]
    omega
  · intro x u y v e
    exact unique_first (increasing b).injective (step a) u v (Fin.ext e)
  intro t g
  rw [mem_Ico] at g
  refine ⟨(⟨t,by omega⟩,⟨s-t,by omega⟩),?_,rfl⟩
  rw [diagonal_iff]
  dsimp
  omega

theorem length (x : Cell a b) :
    (band (ladder a b) (ladder a b x)).card = lengthAt x := by
  have t : ladder a b x = ((x.1.val + x.2.val:ℕ):ℝ) := by simp [ladder,sumLaw,step]
  rw [t,numbered,lengthAt]
  omega

theorem volume [Fintype X] (G : X → ℝ) (α : ℝ) :
    curve G α = (Fintype.card X:ℝ)⁻¹ * ∑ i, credit G α (G i) := by
  rw [curve]
  congr 1
  have t := sum_fiberwise_of_maps_to (s := univ) (g := G)
    (fun i _ => member G i) (fun i => credit G α (G i))
  apply Eq.trans _ t
  refine sum_congr rfl fun s _ => ?_
  have u : (∑ x ∈ band G s, credit G α (G x)) = ∑ _x ∈ band G s, credit G α s :=
    sum_congr rfl fun x h => by rw [(mem _ _ _).mp h]
  apply Eq.trans _ u.symm
  simp [count]

theorem dominates {h : Fin a → ℝ} {k : Fin b → ℝ} (p : StrictMono h)
    (q : StrictMono k) {α : ℝ} (n : 0 ≤ α) :
    curve (sumLaw h k) α ≤ curve (ladder a b) α := by
  rw [volume,volume]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
  apply min_le_min (le_refl _)
  apply mul_le_mul_of_nonneg_right _ n
  unfold count
  rw [length]
  exact_mod_cast size_limit p q x
end Frontier

end ClockNetwork.Intervene.Visibility
