import Formal.ClockLagPowerKnown

/-!
Two matching one-ticket lower guarantees on success over the first quarter cycle, with and without spacing information. Both hold conditionally on either sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}

def Guarantee (G : Game) (S : Set ℝ) (t ε : ℝ) :=
  ∀ p ∈ S, ∀ z W, Allowed (total clock) W →
    G.yes p t z W false ≤ 1/2 - ε ∧ 1/2 + ε ≤ G.yes p t z W true

theorem Guarantee.average (r : Guarantee G S t b) (s : p ∈ S)
    (h : Allowed (total clock) W) (z : ℝ) : 1/2 + b ≤ score G p t z W := by
  obtain ⟨a,c⟩ := r p s z W h
  rw [score]
  linarith

theorem Guarantee.lower (r : Guarantee G S t b) (h : y ≤ b) : Guarantee G S t y := by
  intro p z a W w
  obtain ⟨q,e⟩ := r p z a W w
  constructor <;> linarith

theorem bottom {F : ℝ → ℝ} (v : ∀ p ∈ x::l, 0 < F p) :
    ∃ b > (0:ℝ), ∀ p ∈ x::l, b ≤ F p := by
  obtain ⟨p,a,w⟩ := Finset.exists_min_image (x::l).toFinset F ⟨x,by simp⟩
  exact ⟨F p,v p (List.mem_toFinset.mp a),fun q h => w q (List.mem_toFinset.mpr h)⟩

theorem floor_value {c : ℝ} (v : 0 < b) (z : 0 < c)
    (r : c ≤ y) (s : Short t) (k : ℕ) :
    b * floorRate k * c * t^(2*k+3) ≤ b * (amplitude k t * y) := by
  have m := floor_pos k
  have g := s.1
  have w := achieved s k
  calc
    _ = b * (floorRate k * t^(2*k+3) * c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul w r z.le
      (le_trans (by positivity) w)) v.le

theorem calibrated_ticket (d : Ordered (x::l)) :
    ∃ C > (0:ℝ), ∀ t, Short t → ∃ q : Ticket,
      q.plan = pattern (changes x l) ∧ (LotFrame.single q).fits ∧
      Guarantee (LotFrame.single q) (candidates (x::l)) t (C*t^(2*changes x l+3)) := by
  obtain ⟨P,w,r,_⟩ := PortCut.build d
  obtain ⟨c,v,g⟩ := bottom r
  obtain ⟨b,y,h⟩ := tune (k:=changes x l) (w.raise (by omega))
  refine ⟨b*floorRate (changes x l)*c,mul_pos (mul_pos y (floor_pos _)) v,fun t s => ?_⟩
  obtain ⟨M,m,u⟩ := h t s b (abs_of_pos y).le
  let q : Ticket := ⟨pattern (changes x l),M,m.1⟩
  refine ⟨q,rfl,fun _ => m,fun p a z W j => ?_⟩
  obtain ⟨o,i⟩ := u p (PortCut.inside (d.1 p a)) z W j
  have once (r : Bool) : (LotFrame.single q).yes p t z W r = q.yes p t z W r := by
    simp [LotFrame.Game.yes,LotFrame.single]
  rw [once,once]
  exact ⟨i.le.trans (sub_le_sub_left (floor_value y v (g p a) s _) _),
    (add_le_add_left (floor_value y v (g p a) s _) _).trans o.ge⟩

theorem hidden_ticket (d : Ordered (x::l)) :
    ∃ C > (0:ℝ), ∃ q : Ticket, q.plan = BlindStep.pattern (changes x l) ∧
      (LotFrame.single q).fits ∧ ∀ t, Short t →
      Guarantee (LotFrame.single q) (candidates (x::l)) t (C*t^(4*changes x l+3)) := by
  let k := changes x l
  obtain ⟨P,w,r,_⟩ := PortCut.build d
  let F (p : ℝ) := overlap p^k * P.eval p
  have a (p : ℝ) (s : p ∈ x::l) : 0 < F p := by
    obtain ⟨m,u⟩ := lt_min_iff.mp (d.1 _ s).1
    exact mul_pos (pow_pos (mul_pos m u) k) (r p s)
  obtain ⟨c,v,g⟩ := bottom a
  obtain ⟨b,y,h⟩ := BlindStep.universal k (w.raise (by unfold k;omega))
  obtain ⟨M,m,u⟩ := h b (abs_of_pos y).le
  let q : Ticket := ⟨BlindStep.pattern k,M,m.1⟩
  refine ⟨b*floorRate (2*k)*c,mul_pos (mul_pos y (floor_pos _)) v,q,rfl,
    fun _ => m,fun t s p i z W j => ?_⟩
  obtain ⟨o,e⟩ := u t s.openStep p (PortCut.inside (d.1 _ i)) z W j
  have once (r : Bool) : (LotFrame.single q).yes p t z W r = q.yes p t z W r := by
    simp [LotFrame.Game.yes,LotFrame.single]
  rw [once,once]
  have f := floor_value y v (g p i) s (2*k)
  rw [show 2*(2*k)+3 = 4*changes x l+3 by unfold k;omega,
    show amplitude (2*k) t * F p = BlindStep.weight k t p * P.eval p by
      rw [amplitude,BlindStep.weight,BlindStep.damp,mul_pow,pow_mul];unfold F;ring] at f
  exact ⟨e.le.trans (sub_le_sub_left f _),(add_le_add_left f _).trans o.ge⟩

end ClockNetwork.LagPower
