import Formal.ClockInterveneFrontierAncilla

/-! For any interior false-positive level the optimal test beats chance exactly when two local energy sums coincide. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] [Nonempty X] (G : X → ℝ) {α : ℝ}

omit [Nonempty X] in
theorem total_count : ∑ s ∈ spectrum G, count G s = (Fintype.card X:ℝ) := by
  have a := sum_fiberwise_of_maps_to (s := univ) (g := G)
    (fun i _ => member G i) (fun _ => (1:ℝ))
  simpa [band,count] using a

omit [Nonempty X] in
theorem unit_size (i : Function.Injective G) {s : ℝ} (a : s ∈ spectrum G) : count G s = 1 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  have e : band G (G x) = {x} := by ext y; rw [mem,mem_singleton,i.eq_iff]
  simp [count,e]

theorem normalizer (α : ℝ) :
    (Fintype.card X:ℝ)⁻¹ * ∑ s ∈ spectrum G, count G s * α = α := by
  rw [← sum_mul,total_count,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem gain (p : 0 < α) (q : α < 1) :
    α < curve G α ↔ ¬Function.Injective G := by
  constructor
  · intro e i
    have z : curve G α = α := by
      rw [curve]
      refine Eq.trans ?_ (normalizer G α)
      refine congrArg ((Fintype.card X:ℝ)⁻¹ * ·) (sum_congr rfl fun s a => ?_)
      simp only [credit,unit_size G i a,one_mul,min_eq_right q.le]
    exact e.ne z.symm
  intro n
  obtain ⟨x,y,e,d⟩ := Function.not_injective_iff.mp n
  have b : 1 < count G (G x) := by
    unfold count
    exact_mod_cast one_lt_card.mpr ⟨x,(mem _ _ _).mpr rfl,y,(mem _ _ _).mpr e.symm,d⟩
  apply lt_of_eq_of_lt (normalizer G α).symm
  refine mul_lt_mul_of_pos_left (sum_lt_sum ?_ ?_) (by positivity)
  · intro s a
    have t := count_pos G a
    have c : 1 ≤ count G s := by
      unfold count at *
      exact_mod_cast Nat.succ_le_of_lt (show 0 < (band G s).card by exact_mod_cast t)
    exact mul_le_mul_of_nonneg_left (le_min q.le (le_mul_of_one_le_left p.le c)) t.le
  exact ⟨G x,member G x,mul_lt_mul_of_pos_left
    (lt_min q (lt_mul_of_one_lt_left p b)) (count_pos G (member G x))⟩

omit [Fintype X] [Nonempty X] in
theorem gap_match (h : A → ℝ) (k : B → ℝ)
    (p : Function.Injective h) (q : Function.Injective k) :
    ¬Function.Injective (sumLaw h k) ↔
    ∃ i j u v, h i - h j ≠ 0 ∧ h i - h j = k u - k v := by
  constructor
  · intro d
    obtain ⟨⟨i,v⟩,⟨j,u⟩,e,n⟩ := Function.not_injective_iff.mp d
    change h i + k v = h j + k u at e
    refine ⟨i,j,u,v,?_,by linarith⟩
    intro t
    exact n (Prod.ext (p (by linarith)) (q (by linarith)))
  rintro ⟨i,j,u,v,a,b⟩ y
  have g : (i,v) = (j,u) := y (show h i + k v = h j + k u by linarith)
  exact a (sub_eq_zero.mpr (congrArg h (congrArg Prod.fst g)))

variable [Fintype A] [Fintype B]
variable {h : A → ℝ} {k : B → ℝ}

theorem no_match (e : Function.Injective (sumLaw h k)) :
    cut (first (sumLaw h k)) (signal (A × B)) = Menu.baseline (grid h k) (signal A) (signal B) := by
  funext i j
  have r : first (sumLaw h k) i = first (sumLaw h k) j ↔
      first h (order i).1 + first k (order i).2 =
      first h (order j).1 + first k (order j).2 := by
    rw [show first (sumLaw h k) = sumLaw (grid h k).firstSite (grid h k).secondSite from rfl,
      Menu.energies,Menu.energies]
    rfl
  rw [cut,independent]
  simp only [Menu.baseline,arrange,tensor,withProgram,grid,Laws.clocks,Laws.meters,cut]
  by_cases d : i.1 = i.2 ∧ j.1 = j.2
  · have m : first (sumLaw h k) i = first (sumLaw h k) j → i = j := by
      intro w
      have u : i.1 = j.1 := e (by
        simp only [first,sumLaw,← d.1,← d.2] at w
        unfold sumLaw
        linarith)
      exact Prod.ext u (d.1.symm.trans (u.trans d.2))
    by_cases z : first (sumLaw h k) i = first (sumLaw h k) j
    · simp [m z]
    rw [if_neg z]
    split_ifs <;> simp
    exfalso
    apply z
    rw [r]
    unfold first
    congr 1
  have w : signal A (order i).1 (order j).1 * signal B (order i).2 (order j).2 = 0 := by
    change arrange (tensor (signal A) (signal B)) i j = 0
    rw [← independent,coordinate,if_neg d]
  split_ifs <;> simp [w]

end Frontier

end ClockNetwork.Intervene.Visibility
