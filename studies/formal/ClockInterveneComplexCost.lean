import Formal.ClockInterveneEntryTest

/-! The exact smallest hidden correlation in every product-compatible
profile. The magnitude of the complex sum signal matters, including
when its real part alone vanishes. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

theorem necessary_cost {ρ : Table Box} {ε : ℝ} (h : State ρ)
    (s : Invariant whole ρ) (k : Link ρ ε) : ‖sumPart (rates ρ)‖ ≤ ε := by
  have e : left ρ low high = 0 := left_fixed s _ _ (by
    norm_num [energy,sumLaw,low,high,charge])
  have b := close_entry h (separate_state h) k (slot low) (slot high) (by decide)
  rw [show separate ρ (slot low) (slot high) = left ρ low high * right ρ high low from rfl,
    e,zero_mul,sub_zero] at b
  rw [(read_both h).1]
  exact b

theorem window_bound {ρ : Table Box} {z : ℂ}
    (h : ∀ i j, ρ i j - separate ρ i j =
      z * offsetAt (slot low) (slot high) i j + conj z * offsetAt (slot high) (slot low) i j) :
    Link ρ ‖z‖ := by
  intro F e
  have m : weight ρ F - weight (separate ρ) F =
      z * weight (offsetAt (slot low) (slot high)) F +
      conj z * weight (offsetAt (slot high) (slot low)) F := by
    simp only [weight,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [← sub_mul,h]
      ring
  have t (p q : Box) : weight (offsetAt p q) F = F q p := by
    simp [weight,offsetAt,ite_and]
  rw [← sub_re,m,t,t]
  refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_mul,norm_conj,← mul_add]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    linarith [half_effect e (by decide : slot low ≠ slot high),
      half_effect e (by decide : slot high ≠ slot low)])

theorem source_jump {z w : ℂ} {i j : Pair} (h : source2 z w i j ≠ 0)
    (g : energy i ≠ energy j) : ends i j := by
  have k := built_support (p := low) (q := high) (r := up) (t := down)
    (z := z) (w := w) (i := i) (j := j) h
  rcases k with e|⟨-,e⟩|⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Or.inl e
  · exact Or.inr e
  all_goals norm_num [energy,sumLaw,up,down,charge] at g

theorem pinched_cost {z w : ℂ} (p : productRegion z w) :
    Link (cut whole (productBox z w)) ‖z‖ := by
  have a : State (source2 (lead z) (lead w)) := source_state (by
    rwa [diamond,norm_lead,norm_lead])
  have b : State (source2 (mag z) (mag w)) := source_state (by
    rwa [diamond,norm_mag,norm_mag])
  obtain ⟨s,_,_,t,_⟩ := product_example p
  apply window_bound
  intro i j
  rw [show separate (cut whole (productBox z w)) = _ from separate_cut energy energy a b]
  by_cases x : i = slot low ∧ j = slot high
  · obtain ⟨rfl,rfl⟩ := x
    change (if whole (slot low) = whole (slot high) then signal (productBox z w) low else 0) -
      cut energy _ low high * cut energy _ high low = _
    rw [t]
    norm_num [whole,sumLaw,energy,slot,low,high,charge,cut,flip,offsetAt]
  by_cases y : i = slot high ∧ j = slot low
  · obtain ⟨rfl,rfl⟩ := y
    change (if whole (slot high) = whole (slot low) then signal (productBox z w) (flip low) else 0) -
      cut energy _ high low * cut energy _ low high = _
    rw [conjugate_signal s,t]
    norm_num [whole,sumLaw,energy,slot,low,high,charge,cut,flip,offsetAt]
  simp only [offsetAt,if_neg x,if_neg y,mul_zero,add_zero,sub_eq_zero,
    cut,productBox,tensor,withProgram]
  by_cases e : energy i.1 = energy j.1
  · have u : whole i = whole j ↔ energy i.2 = energy j.2 := by simp [whole,sumLaw,e]
    simp [e,u,mul_ite]
  rw [if_neg e,zero_mul]
  split
  · next g =>
    have r : energy i.2 ≠ energy j.2 := by
      intro he
      apply e
      exact add_right_cancel (show energy i.1 + energy j.2 = energy j.1 + energy j.2 by
        rw [← he]; exact g.trans (by simp [whole,sumLaw,he]))
    by_contra m
    exact not_or.mpr ⟨x,y⟩ (opposite (source_jump (left_ne_zero_of_mul m) e)
      (source_jump (right_ne_zero_of_mul m) r) e g)
  · rfl

end ClockNetwork.Intervene.PairTest
