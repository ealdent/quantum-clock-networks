import Formal.ClockInterveneQuadratures

/-! Necessary regions in the two measured quadratures. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

def diamond (z w : ℂ) := ‖z‖ + ‖w‖ ≤ 1/2
def productRegion (z w : ℂ) := Real.sqrt ‖z‖ + Real.sqrt ‖w‖ ≤ 1/2
def disk (z w : ℂ) := z = 0 ∧ ‖w‖ ≤ 1/4

theorem two_entries {X : Type} [Fintype X] {ρ : Table X} (s : State ρ)
    {p q r t : X} (a : p ≠ q) (b : p ≠ r) (c : p ≠ t)
    (d : q ≠ r) (e : q ≠ t) (f : r ≠ t) : diamond (ρ p q) (ρ r t) := by
  classical
  have h := congrArg Complex.re s.one
  rw [total,re_sum,one_re] at h
  have m : (∑ k ∈ ({p,q,r,t} : Finset X), (ρ k k).re) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun k _ _ => diagonal _ s.gram k).trans_eq h
  rw [sum_insert (by simp [a,b,c]),sum_insert (by simp [d,e]),sum_pair f] at m
  rw [diamond]
  linarith [entry_bound s.gram p q,entry_bound s.gram r t]

theorem diamond_bound {ρ : Table Box} (s : State ρ) :
    diamond (sumPart (rates ρ)) (diffPart (rates ρ)) := by
  rw [(read_both s).1,(read_both s).2,signal,signal]
  exact two_entries s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem root_sum {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    2 * Real.sqrt (x*y) ≤ x+y := by
  rw [Real.sqrt_mul a]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y),Real.sq_sqrt a,Real.sq_sqrt b]

theorem product_bound {p q : Table Pair} (a : State p) (b : State q) :
    productRegion (signal (tensor p q) low) (signal (tensor p q) up) := by
  have x := two_entries a (p := low) (q := high) (r := up) (t := down)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have y := two_entries b (p := high) (q := low) (r := down) (t := up)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change Real.sqrt ‖p low high * q high low‖ + Real.sqrt ‖p up down * q down up‖ ≤ 1/2
  rw [norm_mul,norm_mul]
  unfold diamond at x y
  linarith [root_sum (norm_nonneg (p low high)) (norm_nonneg (q high low)),
    root_sum (norm_nonneg (p up down)) (norm_nonneg (q down up))]

theorem stationary_disk {ρ : Table Box} (s : State ρ) (p : Independent ρ)
    (u : Invariant whole ρ) : disk (sumPart (rates ρ)) (diffPart (rates ρ)) := by
  rw [(read_both s).1,(read_both s).2,← show separate ρ = ρ from p]
  have e : left ρ low high = 0 := left_fixed u _ _ (by
    norm_num [energy,sumLaw,low,high,charge])
  constructor
  · change left ρ low high * right ρ high low = 0
    rw [e,zero_mul]
  change ‖left ρ up down * right ρ down up‖ ≤ 1/4
  rw [norm_mul]
  linarith [mul_le_mul (half_state (left_state s) (by decide : up ≠ down))
    (half_state (right_state s) (by decide : down ≠ up)) (norm_nonneg _) (by norm_num)]

theorem stationary_balanced {ρ : Table Box} (p : Independent ρ) (u : Invariant whole ρ) :
    Balanced ρ := by
  have e := left_fixed u
  rw [← show separate ρ = ρ from p]
  intro i j h
  have k : energy i.1 = energy j.1 := by
    by_contra t
    exact (left_ne_zero_of_mul h) (e _ _ t)
  have m : ∀ a b : Pair, energy a = energy b → (a.1 = b.1 ↔ a.2 = b.2) := by
    rintro ⟨x,y⟩ ⟨z,v⟩
    cases x <;> cases y <;> cases z <;> cases v <;> norm_num [energy,sumLaw,charge]
  exact m _ _ k

end ClockNetwork.Intervene.PairTest
