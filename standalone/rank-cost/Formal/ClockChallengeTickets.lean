import Formal.ClockChallengeNormalize

/-!
A ticket contains a gap, an endpoint and the correct binary label.
Only the prepared state goes to the reader. There are at most 4n
possible inputs, with zero probability entries omitted.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

abbrev Ticket (n : ℕ) := Fin n × Bool × Bool
theorem number : Fintype.card (Ticket n) = 4*n := by
  simp [Ticket]
  omega

def endAt (L : Link H P) (a : Bool) := if a then L.u else L.v
theorem weight_pos (L : Link H P) (a : Bool) : 0 < weight (endAt L a) := by
  unfold endAt
  split
  · exact (mass L).1
  exact (mass L).2

def chance (P : Operator X) (u : X → ℂ) (a : Bool) := weight (piece P u a) / weight u
variable (L : Fin n → Link H P)
def vector (t : Ticket n) := unit (piece P (endAt (L t.1) t.2.1) t.2.2)
def draw (t : Ticket n) := chance P (endAt (L t.1) t.2.1) t.2.2 / 2 / (n:ℝ)

theorem draw_nn (t : Ticket n) : 0 ≤ draw L t :=
  div_nonneg (div_nonneg (div_nonneg (weight_nn _) (weight_nn _)) (by norm_num)) (by positivity)

theorem legal (t : Ticket n) (h : 0 < draw L t) : weight (vector L t) = 1 := by
  apply unit_weight
  by_contra! a
  have e := le_antisymm a (weight_nn _)
  simp [draw,chance,e] at h

theorem label (b : Sharp P) (t : Ticket n) :
    P (vector L t) = if t.2.2 then vector L t else 0 := correct b _ _

theorem total (b : Sharp P) (u : 0 < n) : ∑ t, draw L t = 1 := by
  rw [Fintype.sum_prod_type]
  have e (i : Fin n) (a : Bool) :
      ∑ q, draw L (i,a,q) = 1/2/(n:ℝ) := by
    simp only [draw,← sum_div,Fintype.sum_bool,chance,piece,if_true,Bool.false_eq_true,
      if_false,b.split,div_self (weight_pos (L i) a).ne']
  simp only [Fintype.sum_prod_type,e,sum_const,card_univ,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

end ClockNetwork.Challenge
