import Formal.ClockMixedReferenceStatistics

/-!
The expected size lower bound already holds for the number of
occupied energies, with the same pair of states and all fixed
strictly positive priors. The upper bound pays the entire dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}
open Challenge Storage
variable {n : ℕ} {ε : ℝ}

variable (L : Fin n → Link H P)

def Rate (φ : ℝ → ℝ) : Prop :=
  (∀ w, Law w → ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (M : Lottery H I),
    0 < mistakes L M w ∧ c ≤ M.occupied * φ (mistakes L M w) ∧
      c ≤ M.cost * φ (mistakes L M w)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    ∃ M : Lottery H Unit, M.cost * φ ε ≤ C ∧ Uniform M P ε ∧
      ∀ w, Law w → mistakes L M w ≤ ε)

theorem transfer (s : SymmetricOp H) (e : Exam L) {φ : ℝ → ℝ}
    (a : ∀ x, 0 < x → 0 ≤ φ x) (r : BinaryStates.Rate L φ) : Rate L φ := by
  constructor
  · intro w u
    obtain ⟨c,p,h⟩ := r.1 w u
    refine ⟨c,p,?_⟩
    intro I i M
    obtain ⟨A,d,g⟩ := M.reduce s
    obtain ⟨y,v⟩ := h I A
    rw [d] at v
    rw [same L M e A g]
    exact ⟨y,v,v.trans (mul_le_mul_of_nonneg_right M.occupied_le (a _ y))⟩
  obtain ⟨C,p,h⟩ := r.2
  refine ⟨C,p,fun ε v q => ?_⟩
  obtain ⟨A,k,j,x⟩ := h ε v q
  refine ⟨allow A,k,calibrated A j,?_⟩
  intro w u
  rw [same _ _ e A (fun _ z => allow_reply A z)]
  exact x w u

theorem every_rank (s : SymmetricOp H) (q : Sharp P) (p : 0 < RankCost.rank H P) :
    ∃ L : Fin (RankCost.rank H P) → Link H P, Storage.independent L ∧ Exam L ∧
      Rate L (fun x => (Real.sqrt x)^(RankCost.rank H P)) := by
  obtain ⟨F,g,e,r⟩ := BinaryStates.every_rank s q p
  exact ⟨F,g,e,transfer _ s e (fun x _ => pow_nonneg (Real.sqrt_nonneg x) _) r⟩

theorem calibrated_pair (M : Lottery H I) (e : Exam L) (g : Uniform M P ε)
    {w : Bool → ℝ} (u : Law w) : mistakes L M w ≤ ε := by
  have b := g _ (e.states false)
  have c := g _ (e.states true)
  simp only [e.separates,Bool.false_eq_true,if_false,sub_zero] at b
  simp only [e.separates,if_true] at c
  have h := mul_le_mul_of_nonneg_left (abs_le.mp b).2 (u.pos false).le
  have y : 1 - M.reply (pooled L true) ≤ ε := by linarith [(abs_le.mp c).1]
  unfold mistakes risk
  exact (add_le_add h (mul_le_mul_of_nonneg_left y (u.pos true).le)).trans_eq
    (by rw [← add_mul,u.total,one_mul])

end ClockNetwork.MixedReference
