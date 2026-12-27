import Formal.ClockLagPowerEnvelope

/-!
Recover each lag power by a fixed linear combination of evaluations. The coefficients are independent of the frame, detector, prior and population.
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

def sample (i : ℕ) : ℝ := (1/2:ℝ)^i

theorem filters (N k : ℕ) : ∃ R : ℝ[X], R.natDegree ≤ N ∧
    ∀ e ≤ N, R.eval (sample e) = if e = k then 1 else 0 := by
  let A := (Finset.range (N+1)).image sample
  obtain ⟨R,b,h⟩ := LotSign.table A (fun z => if z = sample k then 1 else 0)
  have q : A.card ≤ N+1 := card_image_le.trans (by simp)
  refine ⟨R,by omega,fun e r => ?_⟩
  have g : Function.Injective sample := pow_right_injective₀ (by norm_num) (by norm_num)
  rw [h _ (mem_image_of_mem _ (mem_range.mpr (by omega)))]
  simp only [g.eq_iff]

def filterPoly (N k : ℕ) := (filters N k).choose

def coeff (N k : ℕ) (f : ℝ → ℝ → ℝ) (p : ℝ) :=
  ∑ i ∈ Finset.range (N+1), (filterPoly N k).coeff i * f p (sample i)

def part (N K : ℕ) (f : ℝ → ℝ → ℝ) (p u : ℝ) :=
  ∑ j ∈ Finset.range (N+1), if j < K then coeff N j f p * u^j else 0

theorem atom (h : e ≤ N) (k : ℕ) (p c : ℝ) (a : ℕ) :
    coeff N k (LagMoment.term c a e) p = if e = k then c * overlap p^a else 0 := by
  obtain ⟨d,g⟩ := (filters N k).choose_spec
  change (filterPoly N k).natDegree ≤ N at d
  have v : (filterPoly N k).eval (sample e) = if e = k then 1 else 0 := g e h
  have r (i : ℕ) : sample i ^ e = sample e ^ i := by
    rw [sample,sample,← pow_mul,← pow_mul,Nat.mul_comm i e]
  calc
    _ = c * overlap p^a * (filterPoly N k).eval (sample e) := by
      rw [coeff,eval_eq_sum_range' (Nat.lt_succ_of_le d),mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [LagMoment.term,r]
      ring
    _ = _ := by rw [v];split <;> ring

theorem linear (N k : ℕ) (f g : ℝ → ℝ → ℝ) (p : ℝ) :
    coeff N k (fun x v => f x v + g x v) p = coeff N k f p + coeff N k g p := by
  simp only [coeff, mul_add,sum_add_distrib]

theorem first (h : e ≤ N) (k : ℕ) (p u c : ℝ) (a : ℕ) :
    part N k (LagMoment.term c a e) p u = if e < k then LagMoment.term c a e p u else 0 := by
  rw [part,sum_eq_single_of_mem e (mem_range.mpr (by omega))]
  · rw [atom h,if_pos rfl,LagMoment.term]
  intro j _ b
  rw [atom h,if_neg (Ne.symm b),zero_mul,ite_self]

theorem plus (N k : ℕ) (f g : ℝ → ℝ → ℝ) :
    part N k (fun p u => f p u + g p u) =
      fun p u => part N k f p u + part N k g p u := by
  funext p u
  simp only [part,linear,add_mul,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> ring

theorem recover (h : Terms N f) (p u : ℝ) :
    f p u = ∑ j ∈ Finset.range (N+1), coeff N j f p * u^j := by
  have r : f = part N (N+1) f := by
    induction h with
    | @one c a e n l b y =>
      funext x z
      rw [first (b.trans y),if_pos (by omega)]
    | add _ _ x y =>
      rw [plus,← x,← y]
  conv_lhs => rw [r]
  exact sum_congr rfl fun _ a => if_pos (mem_range.mp a)

end ClockNetwork.LagPower
