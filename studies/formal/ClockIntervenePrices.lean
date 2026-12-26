import Formal.ClockInterveneClip

/-! Exact lower and upper bounds on the correlation required to imitate
an arbitrary product-compatible four-rate profile. Worst absolute rate
error equals total variation on fair two-bit tables. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

def stationaryBox (z w : ℂ) := cut whole (productBox z w)

theorem optimal_copy {z w : ℂ} (h : productRegion z w) :
    State (stationaryBox z w) ∧ Invariant whole (stationaryBox z w) ∧
    Link (stationaryBox z w) ‖z‖ ∧ rates (stationaryBox z w) = prediction z w ∧
    records (stationaryBox z w) = fairTable (prediction z w) := by
  obtain ⟨s,_,b,k,l⟩ := product_example h
  have m : rates (productBox z w) = prediction z w := by rw [four_rates s,k,l]
  refine ⟨cut_state _ s,fixed _ _,pinched_cost h,?_,?_⟩
  · rw [← m]
    exact funext fun i => funext fun j => same_rate _ i j
  rw [← m,← balanced_table s b]
  funext i j r t
  rw [records,records,stationaryBox,same_counts]

theorem profile_price {p : Profile} (g : productRegion (sumPart p) (diffPart p))
    (c d : ℝ) (e : 0 ≤ d) :
    (∃ ρ, State ρ ∧ Invariant whole ρ ∧ Link ρ c ∧
      ∀ a b, |p a b - rates ρ a b| ≤ d) ↔ ‖shrink d (sumPart p)‖ ≤ c := by
  constructor
  · rintro ⟨ρ,s,u,b,f⟩
    exact (fits_box f).trans (necessary_cost s u b)
  intro m
  obtain ⟨s,u,l,k,_⟩ := optimal_copy (shrink_product g e)
  refine ⟨_,s,u,fun F h => (l F h).trans m,?_⟩
  rw [k]
  exact shrink_error e p

theorem fair_tv {ρ σ : Table Box} {p q : Profile} (s : records ρ = fairTable p)
    (t : records σ = fairTable q) (a b : Bool) : radius ρ σ a b = |p a b - q a b| := by
  change (∑ r, ∑ y, |records ρ a b r y - records σ a b r y|)/2 = _
  rw [s,t]
  simp only [Fintype.sum_bool,fairTable,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false,
    ← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    show (1-p a b) - (1-q a b) = -(p a b - q a b) by ring,abs_neg]
  ring

theorem record_price {ρ : Table Box} (s : State ρ) (g : Independent ρ)
    (fair : records ρ = fairTable (rates ρ)) (c d : ℝ) (e : 0 ≤ d) :
    (∃ σ, State σ ∧ Invariant whole σ ∧ Link σ c ∧
      ∀ a b, radius ρ σ a b ≤ d) ↔ ‖shrink d (sumPart (rates ρ))‖ ≤ c := by
  have k := (independent_iff (rates ρ)).mp ⟨ρ,s,g,rfl⟩
  constructor
  · rintro ⟨σ,h,u,b,f⟩
    exact (profile_price k _ _ e).mp
      ⟨σ,h,u,b,fun a b => (event_to_table ρ σ s h a b).trans (f a b)⟩
  intro m
  obtain ⟨v,u,l,_,r⟩ := optimal_copy (shrink_product k e)
  refine ⟨_,v,u,fun F h => (l F h).trans m,?_⟩
  intro a b
  rw [fair_tv fair r]
  exact shrink_error e _ _ _

theorem exact_price {p : Profile} (g : productRegion (sumPart p) (diffPart p)) (c : ℝ) :
    (∃ ρ, State ρ ∧ Invariant whole ρ ∧ Link ρ c ∧ rates ρ = p) ↔ ‖sumPart p‖ ≤ c := by
  constructor
  · rintro ⟨ρ,s,u,k,rfl⟩
    exact necessary_cost s u k
  intro h
  obtain ⟨s,u,l,k,_⟩ := optimal_copy g
  exact ⟨_,s,u,fun F m => (l F m).trans h,k.trans (encode _)⟩

end ClockNetwork.Intervene.PairTest
