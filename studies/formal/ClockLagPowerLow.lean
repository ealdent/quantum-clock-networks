import Formal.ClockLagPowerRemainder

/-!
If low powers alone were strictly successful then they would also give a population witness of insufficient degree. At known step retain exponents below k. With the step hidden retain exponents below 2k.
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

theorem calibrated (r : Terms N f) (k : ℕ) (u : ℝ) :
    ∃ P : ℝ[X], Witness (2*k+2) P ∧ ∀ p, P.eval p = skew p * part N k f p u := by
  induction r with
  | @one c a e n l h b =>
    by_cases j : e < k
    · obtain ⟨P,w,v⟩ := LagMoment.monomial (c*u^e) a
      refine ⟨P,w.raise (by omega),fun p => ?_⟩
      rw [v, first (h.trans b),if_pos j,LagMoment.term]
      ring
    refine ⟨_,PortPoly.vanishing _,fun p => ?_⟩
    rw [first (h.trans b),if_neg j,eval_zero,mul_zero]
  | add _ _ i j =>
    obtain ⟨P,w,v⟩ := i
    obtain ⟨Q,y,a⟩ := j
    exact ⟨P+Q,LagMoment.together w y,fun p => by rw [eval_add,v,a,plus,mul_add]⟩

theorem hidden (A : Scheme S m) (r : Terms N f) (k : ℕ) (v : 4*k-2 ≤ m) (δ : ℝ) :
    ∃ P : ℝ[X], Witness (2*k+2) P ∧ ∀ p ∈ Set.Ioo (0:ℝ) 1,
      P.eval p = skew p * A.avg δ (part N (2*k) f) p := by
  induction r with
  | @one c a e n l h b =>
    by_cases j : e < 2*k
    · obtain ⟨P,w,z⟩ := LagMoment.monomial (c*(δ^e*A.coeff e)) (a-LagMoment.reduceBy e)
      refine ⟨P,w.raise (by unfold LagMoment.reduceBy;omega),fun p d => ?_⟩
      have a1 : part n (2*k) (LagMoment.term c a e) = LagMoment.term c a e := by
        funext x y
        rw [first (h.trans b),if_pos j]
      rw [z,a1,A.retained d l h (by omega)]
    refine ⟨_,PortPoly.vanishing _,fun p _ => ?_⟩
    simp only [LagMoment.Scheme.avg,first (h.trans b),if_neg j,eval_zero,mul_zero,sum_const_zero]
  | add _ _ i j =>
    obtain ⟨P,w,y⟩ := i
    obtain ⟨Q,z,a⟩ := j
    refine ⟨P+Q,LagMoment.together w z,fun p d => ?_⟩
    rw [eval_add,y _ d,a _ d,plus,A.linear,mul_add]

theorem fixed_point (d : Ordered (x::l)) (r : Terms N f) (u : ℝ) :
    ∃ p ∈ x::l, skew p * part N (changes x l) f p u ≤ 0 := by
  obtain ⟨P,w,y⟩ := calibrated r (changes x l) u
  by_contra! j
  have q := PortCut.required w d (fun p h => by rw [y];exact j p h)
  omega

theorem some_node (A : Scheme (candidates (x::l)) (4*changes x l-2))
    (d : Ordered (x::l)) (r : Terms N f) (δ : ℝ) :
    ∃ p ∈ x::l, ∃ j, skew p * part N (2*changes x l) f p
      (LagMoment.node (4*changes x l-2) A.ratio δ j) ≤ 0 := by
  obtain ⟨P,w,y⟩ := hidden A r (changes x l) le_rfl δ
  by_contra! j
  have z (p : ℝ) (h : p ∈ x::l) : 0 < P.eval p := by
    obtain ⟨a,b⟩ := lt_min_iff.mp (d.1 p h).1
    rw [y _ ⟨a,by linarith⟩]
    exact A.pos h _ (j p h)
  have q := PortCut.required w d z
  omega

end ClockNetwork.LagPower
