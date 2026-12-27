import Formal.ClockLagShapeStability

/-!
A finite population catalogue with k changes puts the best lag degree between k and 2k. The upper end is achieved whenever its full worst port count is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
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
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

theorem domain (h : Ordered (x::l)) (v : U ⊆ Set.Ioc (0:ℝ) 1)
    (e : U.Nonempty) (c : IsCompact U) : Domain (candidates (x::l)) U := by
  refine ⟨fun p g => PortCut.inside (h.1 p g),v,⟨x,by simp [PortCut.candidates]⟩,e,?_,c⟩
  rw [show candidates (x::l) = ↑(x::l).toFinset by ext;simp [PortCut.candidates]]
  exact (x::l).toFinset.finite_toSet.isCompact

theorem lower (d : Ordered (x::l)) (e : U.Nonempty) (v : Test (candidates (x::l)) U n m) :
    changes x l ≤ m := by
  obtain ⟨u,q⟩ := e
  obtain ⟨f,r,h⟩ := v
  obtain ⟨P,b,w⟩ := LotFrame.restrict u r.reduce
  have a := PortCut.required b d (fun p j => by rw [w];exact h _ j u q)
  omega

theorem spread (w : Witness (2*j+2) P) (b : i+j=k+1) :
    ∃ f, Level (4*k+3) (2*k) f ∧ ∀ p u,
      skew p * f p u = overlap p^(k+i) * u^(2*k) * P.eval p := by
  induction j generalizing i P with
  | zero =>
    refine ⟨_,zero (by omega) _,fun p u => ?_⟩
    rw [w.small,eval_zero,mul_zero,mul_zero]
  | succ j ih =>
    obtain ⟨c,Q,y,r⟩ := (w.raise
      (show 2*(j+1)+2 ≤ 2*j+2+2 by omega)).reduce (n:=2*j+2) (by omega)
    obtain ⟨g,v,o⟩ := ih (i:=i+1) y (by omega)
    have z : Level (4*k+3) (2*k) (LagMoment.term c (k+i) (2*k)) :=
      .one c (by omega) (by omega) (by omega) le_rfl
    refine ⟨_,z.add v,fun p u => ?_⟩
    rw [mul_add,o,r p,LagMoment.term,← Nat.add_assoc,pow_succ]
    ring

theorem upper (d : Ordered (x::l)) (v : U ⊆ Set.Ioc (0:ℝ) 1) :
    Test (candidates (x::l)) U (4*changes x l+3) (2*changes x l) := by
  obtain ⟨P,w,r,_⟩ := PortCut.build d
  obtain ⟨f,h,y⟩ := spread (i:=0) (j:=changes x l+1) (k:=changes x l)
    (w.raise (by omega)) (by omega)
  refine ⟨f,h,fun p a u b => ?_⟩
  obtain ⟨j,l⟩ := lt_min_iff.mp (d.1 _ a).1
  have o : 0 < PortPoly.overlap p := mul_pos j l
  rw [y]
  exact mul_pos (mul_pos (pow_pos o _) (pow_pos (v b).1 _)) (r _ a)

theorem band (d : Ordered (x::l)) (g : Domain (candidates (x::l)) U) :
    ∃ m ∈ Finset.Icc (changes x l) (2*changes x l),
      Best (candidates (x::l)) U m ∧
      ∀ n, 2*m+3 ≤ n → Rate (candidates (x::l)) U n (2*m+3) := by
  obtain ⟨m,k,y,r⟩ := saturate g (upper d g.positive)
  obtain ⟨_,h⟩ := y.1
  exact ⟨m,Finset.mem_Icc.mpr ⟨lower d g.ratios h,k⟩,y,r⟩

theorem maximum (d : Ordered (x::l)) (g : Domain (candidates (x::l)) U)
    (s : Short t) (h : ∀ n, LotFrame.Reads (candidates (x::l)) (steps U t) n →
      4*changes x l+3 ≤ n) (b : 4*changes x l+3 ≤ n) :
    Rate (candidates (x::l)) U n (4*changes x l+3) := by
  obtain ⟨m,j,q,r⟩ := band d g
  obtain ⟨a,v⟩ := q.1
  have w := h _ (LotFrame.forget (physical g s (compact_test v)))
  have z := (Finset.mem_Icc.mp j).2
  specialize r n (by omega)
  rwa [show 2*m+3 = 4*changes x l + 3 by omega] at r

end ClockNetwork.LagShape
