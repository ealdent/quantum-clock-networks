import Formal.ClockPortReadCriterion

/-!
A common positive margin at a given port count exists exactly when the same polynomial criterion holds on the closure of the population set.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ}

variable {S : Set ℝ}

def Margin (S : Set ℝ) (n : ℕ) :=
  ∃ l : Layout, BatchRead.size l ≤ n ∧ ∃ M, Effect M ∧ ∃ u : ℝ, 1/2 < u ∧
    ∀ p ∈ S, ∀ a W, Allowed (UnitaryClock.total OddFlip.clock) W →
      u ≤ ShellSign.outcome OddFlip.clock (qubit p) l.date (-l.date) M a W

def JointMargin (S : Set ℝ) (t : ℝ) (n : ℕ) :=
  ∃ l : Layout, BatchRead.size l ≤ n ∧ BatchRead.OnGrid l {t} ∧
    ∃ u : ℝ, 1/2 < u ∧ BatchRead.Attains OddFlip.clock (fun i : S => qubit i.val) l.date u

theorem continuous (d : I → ℝ) (M : Operator (I → Lab)) (a : ℝ) (W : Mat Lab) :
    Continuous (fun p => ShellSign.outcome OddFlip.clock (qubit p) d (-d) M a W) := by
  have c : Continuous qubit := by
    refine continuous_pi fun i => Complex.continuous_ofReal.comp (Continuous.sqrt ?_)
    fin_cases i
    · exact continuous_const.sub continuous_id
    exact continuous_id
  have j := (OddPath.record OddFlip.clock a W).comp c
  exact ((((OddPath.physical d M).comp j).add continuous_const).sub
    ((OddPath.physical (-d) M).comp j)).div_const _

theorem extend_margin (m : Margin S n) : Reads (closure S) n := by
  obtain ⟨l,b,T,w,v,g,h⟩ := m
  refine ⟨l,b,T,w,fun p e a W r => g.trans_le ?_⟩
  exact closure_minimal (fun q k => h q k a W r)
    (isClosed_le continuous_const (continuous _ _ a W)) e

theorem guarantee (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (r : SignTest (closure S) n) : JointMargin S t n := by
  have x := minimum e.closure r
  obtain ⟨P,b,y⟩ := r
  let k := (n-3)/2
  have m : 2*k+3 ≤ n ∧ n ≤ 2*k+4 := by unfold k;omega
  obtain ⟨δ,p,z⟩ := universal h k (b.raise m.2)
  obtain ⟨M,w,a⟩ := z δ (abs_of_pos p).le
  obtain ⟨c,j,v⟩ := (isCompact_Icc.closure_of_subset s).exists_isMinOn e.closure P.continuous.continuousOn
  refine ⟨layout t k,(count t k).le.trans m.1,locations t k,1/2+δ*P.eval c,
    lt_add_of_pos_right _ (mul_pos p (y c j)),M,w,?_⟩
  intro q u W l o
  obtain ⟨g,r⟩ := a q (s q.property) u W l
  have b : δ*P.eval c ≤ δ*P.eval q.val :=
    mul_le_mul_of_nonneg_left (v (subset_closure q.property)) p.le
  unfold state at g r
  cases o <;> simp only [BatchRead.success,BatchRead.outcome,Bool.false_eq_true,if_true,if_false,g,r] <;>
    linarith

theorem average (b : JointMargin S t n) : Margin S n := by
  obtain ⟨l,k,_,v,y,M,g,h⟩ := b
  refine ⟨l,k,M,g.1,v,y,fun p j a W w => ?_⟩
  have u := h ⟨p,j⟩ a W w true
  have z := h ⟨p,j⟩ a W w false
  simp only [BatchRead.success,BatchRead.outcome,Bool.false_eq_true,if_true,if_false] at u z
  unfold ShellSign.outcome
  linarith

theorem uniform (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Margin S n ↔ SignTest (closure S) n) ∧ (SignTest (closure S) n ↔ JointMargin S t n) := by
  have b : Margin S n → SignTest (closure S) n :=
    fun w => lower (closure_minimal s isClosed_Icc) (extend_margin w)
  exact ⟨⟨b,fun w => average (guarantee s e h w)⟩,⟨guarantee s e h,fun w => b (average w)⟩⟩

end ClockNetwork.PortRead
