import Formal.ClockInterveneCorner

/-! Continuous mixtures on the fixed four-qubit space. No label giving
away the choice of mixture component is supplied to the detector. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

variable {X Y : Type}

def mix (t : ℝ) (ρ σ : Table X) : Table X :=
  fun i j => (t:ℂ) * ρ i j + (1-t) * σ i j

theorem scale_pos {F : Table X} (h : Positive F) {t : ℝ} (p : 0 ≤ t) :
    Positive (fun i j => (t:ℂ) * F i j) := by
  obtain ⟨D,inst,v,k⟩ := h
  refine ⟨D,inst,fun i y => (↑(Real.sqrt t) : ℂ) * v i y,?_⟩
  intro i j
  dsimp only
  rw [k,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [map_mul,conj_ofReal,mul_mul_mul_comm (↑(Real.sqrt t) : ℂ),← ofReal_mul,
    Real.mul_self_sqrt p]

theorem mix_state [Fintype X] {ρ σ : Table X} (s : State ρ) (r : State σ)
    {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) : State (mix t ρ σ) := by
  constructor
  · have x := s.one
    have y := r.one
    unfold total at *
    simp only [mix,sum_add_distrib,← mul_sum,x,y]; ring
  have z := plus_pos (scale_pos s.gram p) (scale_pos r.gram (sub_nonneg.mpr q))
  simp only [ofReal_sub,ofReal_one] at z
  exact z

theorem mix_fixed {H : X → ℝ} {ρ σ : Table X} (s : Invariant H ρ) (r : Invariant H σ)
    (t : ℝ) : Invariant H (mix t ρ σ) := by
  intro i j e
  simp [mix,s i j e,r i j e]

theorem mix_equal (t : ℝ) (ρ : Table X) : mix t ρ ρ = ρ := by
  funext i j
  rw [mix]; ring

theorem same_marginals [Fintype X] [Fintype Y] {ρ : Table (X × Y)} (s : State ρ)
    (t : ℝ) : separate (mix t ρ (separate ρ)) = separate ρ := by
  obtain ⟨a,b⟩ := marginals (left_state s) (right_state s)
  have x : left (mix t ρ (separate ρ)) = mix t (left ρ) (left (separate ρ)) := by
    funext i j
    simp only [left,mix,sum_add_distrib,← mul_sum]
  have y : right (mix t ρ (separate ρ)) = mix t (right ρ) (right (separate ρ)) := by
    funext i j
    simp only [right,mix,sum_add_distrib,← mul_sum]
  rw [separate,x,y,show left (separate ρ) = _ from a,show right (separate ρ) = _ from b,
    mix_equal,mix_equal]
  rfl

theorem mix_count (ρ σ : Table Box) (t : ℝ) (a b r s : Bool) :
    count (mix t ρ σ) a b r s =
      (t:ℂ) * count ρ a b r s + (1-t) * count σ a b r s := by
  simp only [count,weight,set,mix,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def linked (t : ℝ) := mix t shadow (separate shadow)

theorem linked_valid {t : ℝ} (h : 0 ≤ t) (q : t ≤ 1) :
    State (linked t) ∧ Invariant whole (linked t) ∧ Link (linked t) (t/4) := by
  refine ⟨mix_state shadow_model.1 (separate_state shadow_model.1) h q,
    mix_fixed shadow_model.2.1 (by rw [washed_eq]; exact washed_state.2.1) _,
    link_from_corner (by positivity) ?_⟩
  intro i j
  rw [linked,same_marginals shadow_model.1,mix,ofReal_div,ofReal_ofNat]
  have w := shadow_difference i j
  rw [ofReal_div,ofReal_one,ofReal_ofNat] at w
  linear_combination (t:ℂ)*w

theorem linked_count (t : ℝ) (a b r s : Bool) :
    count (linked t) a b r s =
      (t:ℂ) * count target a b r s + (1-t) * (1/4) := by
  rw [linked,mix_count,washed_eq,washed_count,shadow,same_counts]

end ClockNetwork.Intervene.PairTest
