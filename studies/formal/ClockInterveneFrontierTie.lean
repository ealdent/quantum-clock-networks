import Formal.ClockInterveneFrontierRanks

/-! A device ties at a selected size if and only if each cell either has maximal multiplicity or already receives full credit. In the linear regime any tie forces a minimal number of distinct energies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable {a b : ℕ} {h : Fin a → ℝ} {k : Fin b → ℝ} {α : ℝ}

theorem ties (p : StrictMono h) (q : StrictMono k) (u : 0 < α) :
    curve (sumLaw h k) α = curve (ladder a b) α ↔
      ∀ x, count (sumLaw h k) (sumLaw h k x) = (lengthAt x:ℝ) ∨
            1 ≤ count (sumLaw h k) (sumLaw h k x) * α := by
  let G := sumLaw h k
  let L := ladder a b
  have m (x : Cell a b) : count G (G x) ≤ count L (L x) := by
    unfold count G L
    rw [length]
    exact_mod_cast size_limit p q x
  have r (x : Cell a b) : credit G α (G x) = credit L α (L x) ↔
      count G (G x) = (lengthAt x:ℝ) ∨ 1 ≤ count G (G x) * α := by
    have w : count L (L x) = (lengthAt x : ℝ) := by unfold count L; rw [length]
    rw [← w,credit,credit]
    constructor
    · intro s
      by_cases e : 1 ≤ count G (G x) * α
      · exact Or.inr e
      have t := lt_of_not_ge e
      left
      rcases lt_or_eq_of_le (m x) with j|j
      · rw [min_eq_right t.le] at s
        exact ((lt_min t (mul_lt_mul_of_pos_right j u)).ne s).elim
      exact j
    rintro (e|e)
    · rw [e]
    rw [min_eq_left e,min_eq_left (e.trans (mul_le_mul_of_nonneg_right (m x) u.le))]
  have z (x : Cell a b) (_ : x ∈ (univ : Finset (Cell a b))) :
      credit G α (G x) ≤ credit L α (L x) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right (m x) u.le)
  rw [volume,volume]
  constructor
  · intro e x
    haveI : Nonempty (Cell a b) := ⟨x⟩
    exact (r x).mp ((sum_eq_sum_iff_of_le z).mp (mul_left_cancel₀ (by positivity) e)
      x (mem_univ _))
  exact fun w => congrArg _ (sum_congr rfl fun x _ => (r x).mpr (w x))

theorem distinct_count [Fintype X] (G : X → ℝ) :
    ((spectrum G).card : ℝ) = ∑ i, (count G (G i))⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := G) (fun x _ => member G x)]
  have z (s : ℝ) (v : s ∈ spectrum G) : ∑ i ∈ band G s, (count G (G i))⁻¹ = 1 := by
    apply Eq.trans (b := ∑ _i ∈ band G s, (count G s)⁻¹)
    · exact sum_congr rfl fun x p => by rw [(mem _ _ _).mp p]
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (count_pos G v).ne'
  exact (by simp : ((spectrum G).card:ℝ) = ∑ _s ∈ spectrum G, (1:ℝ)).trans
    (sum_congr rfl fun s v => (z s v).symm)

theorem few_sums (p : StrictMono h) (q : StrictMono k)
    (u : 0 < α) (v : (min a b:ℕ)*α ≤ 1)
    (w : curve (sumLaw h k) α = curve (ladder a b) α) :
    (spectrum (sumLaw h k)).card ≤ a+b-1 := by
  have j : (spectrum (ladder a b)).card ≤ a+b-1 := by
    have r : spectrum (ladder a b) ⊆ (range (a+b-1)).image (Nat.cast : ℕ → ℝ) := by
      intro s y
      obtain ⟨⟨i,l⟩,_,rfl⟩ := mem_image.mp y
      exact mem_image.mpr ⟨i.val+l.val,mem_range.mpr (by omega),by simp [ladder,sumLaw,step]⟩
    exact (card_le_card r).trans (card_image_le.trans (card_range _).le)
  refine le_trans (le_of_eq ?_) j
  suffices e : ((spectrum (sumLaw h k)).card:ℝ) = ((spectrum (ladder a b)).card:ℝ) by
    exact_mod_cast e
  rw [distinct_count,distinct_count]
  refine sum_congr rfl fun x _ => congrArg Inv.inv ?_
  have r := (ties p q u).mp w x
  unfold count at *
  rw [length]
  rcases r with z|z
  · exact z
  refine le_antisymm (by exact_mod_cast size_limit p q x) ?_
  apply le_of_mul_le_mul_right _ u
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show lengthAt x ≤ min a b from min_le_left _ _)) u.le).trans (v.trans z)
end Frontier

end ClockNetwork.Intervene.Visibility
