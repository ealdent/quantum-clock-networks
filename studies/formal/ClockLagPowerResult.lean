import Formal.ClockLagPowerAttain

/-!
At any fixed larger port cap the optimal worst-case excess success keeps the same power. Withholding the step on a sufficiently broad interval doubles the incremental exponent for each change.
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

def SharpRate (S : Set ℝ) (T : ℝ → Set ℝ) (n d : ℕ) :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t, Short t →
    (∃ q : Ticket, (LotFrame.single q).cap n ∧ (LotFrame.single q).fits ∧
      ∀ z ∈ T t, Guarantee (LotFrame.single q) S z (c*t^d)) ∧
    (∀ G : Game, G.cap n → ∃ p ∈ S, ∃ z ∈ T t, ∃ W, Allowed (total clock) W ∧
      score G p z 0 W ≤ 1/2+C*t^d)

theorem singleton (d : Ordered (x::l)) (a : 2*changes x l+3 ≤ n) :
    SharpRate (candidates (x::l)) (fun t => {t}) n (2*changes x l+3) := by
  obtain ⟨c,v,y⟩ := calibrated_ticket d
  refine ⟨c,v,_,positive (n-3),fun t s => ⟨?_,?_⟩⟩
  · obtain ⟨q,e,u,w⟩ := y t s
    refine ⟨q,fun _ => ?_,u,fun z h => ?_⟩
    · change BlindStep.width q.plan ≤ n
      rw [e,width]
      exact a
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ w
  intro G g
  obtain ⟨p,h,w⟩ := known d g s
  exact ⟨p,h,t,rfl,w⟩

theorem broad (d : Ordered (x::l)) :
    ∃ α ∈ Set.Ioo (0:ℝ) 1, ∀ β ∈ Set.Ioc (0:ℝ) α, ∀ n, 4*changes x l+3 ≤ n →
      SharpRate (candidates (x::l)) (fun t => Set.Icc (β*t) t) n (4*changes x l+3) := by
  obtain ⟨A⟩ := LagMoment.create d (4*changes x l-2)
  refine ⟨fraction A,fraction_range A,fun β h n a => ?_⟩
  obtain ⟨c,g,q,e,v,y⟩ := hidden_ticket d
  refine ⟨c*β^(4*changes x l+3),mul_pos g (pow_pos h.1 _),_,positive (n-3),
    fun t s => ⟨?_,?_⟩⟩
  · refine ⟨q,fun _ => ?_,v,fun z w => ?_⟩
    · change BlindStep.width q.plan ≤ n
      rw [e,BlindStep.cost]
      exact a
    have j := mul_pos h.1 s.1
    apply (y z ⟨j.trans_le w.1,w.2.trans s.2⟩).lower
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le w.1 _) g.le
  intro G b
  obtain ⟨p,i,z,m,u⟩ := unknown A d b s
  exact ⟨p,i,z,⟨(mul_le_mul_of_nonneg_right h.2 s.1.le).trans m.1,m.2⟩,u⟩

theorem quartet :
    (∀ n, 9 ≤ n → SharpRate SevenSteps.family (fun t => {t}) n 9) ∧
    ∃ α ∈ Set.Ioo (0:ℝ) 1, ∀ β ∈ Set.Ioc (0:ℝ) α, ∀ n, 15 ≤ n →
      SharpRate SevenSteps.family (fun t => Set.Icc (β*t) t) n 15 := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have q := broad d
  have r (n : ℕ) := singleton (n:=n) d
  have j : changes (1/10) [4/5,3/10,3/5] = 3 := by norm_num [PortCut.changes,PortCut.side]
  rw [j] at q r
  exact ⟨r,q⟩

end ClockNetwork.LagPower
