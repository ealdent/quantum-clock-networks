import Formal.ClockMixedReferenceRate

/-!
A uniformly accurate lottery must in particular discriminate the
fixed pair. Also handle rank zero, where every normalized branch
has at least one occupied energy.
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

def Budget (H P : Operator X) (φ : ℝ → ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    (∀ (I : Type) [Fintype I] (M : Lottery H I), Uniform M P ε →
      c ≤ M.occupied * φ ε ∧ c ≤ M.cost * φ ε) ∧
    ∃ M : Lottery H Unit, M.cost * φ ε ≤ C ∧ Uniform M P ε

theorem budget (L : Fin n → Link H P) (e : Exam L) {φ : ℝ → ℝ}
    (m : MonotoneOn φ (Set.Ici 0)) (r : Rate L φ) : Budget H P φ := by
  obtain ⟨c,h,g⟩ := r.1 _ fair
  obtain ⟨C,v,k⟩ := r.2
  refine ⟨c,C,h,v,fun ε p q => ⟨?_,?_⟩⟩
  · intro I i M u
    obtain ⟨z,l,j⟩ := g I M
    have a := m (Set.mem_Ici.mpr z.le) (Set.mem_Ici.mpr p.le) (calibrated_pair L M e u fair)
    have b : 0 ≤ M.occupied := sum_nonneg fun _ _ => mul_nonneg (M.nonneg _) (Nat.cast_nonneg _)
    exact ⟨l.trans (mul_le_mul_of_nonneg_left a b),
      j.trans (mul_le_mul_of_nonneg_left a (b.trans M.occupied_le))⟩
  obtain ⟨M,a,b,_⟩ := k ε p q
  exact ⟨M,a,b⟩

theorem positive_dimension (s : SymmetricOp H) (M : Lottery H I) : 1 ≤ M.occupied := by
  obtain ⟨A,w,_⟩ := M.reduce s
  rw [← w,← A.total]
  apply sum_le_sum
  intro i _
  apply le_mul_of_one_le_right (A.nonneg i)
  letI := A.finite i
  have p : Nonempty (A.space i) := by
    by_contra! d
    have t := (A.reader i).r.normalized
    simp [weight] at t
  change (1:ℝ) ≤ (Fintype.card (A.space i):ℝ)
  exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr p)

theorem half_lottery (s : SymmetricOp H) (q : Sharp P) :
    Budget H P (fun x => (Real.sqrt x)^(RankCost.rank H P)) := by
  rcases (RankCost.rank H P).eq_zero_or_pos with g|g
  · rw [g]
    refine ⟨1,1,by norm_num,by norm_num,fun ε p _ => ⟨?_,?_⟩⟩
    · intro I i M _
      simpa using And.intro (positive_dimension s M) ((positive_dimension s M).trans M.occupied_le)
    obtain ⟨A,k,j⟩ := Challenge.sufficient (RankCost.unit_cost s q g p.le).1
    exact ⟨allow A,by simp [allow_cost,k],calibrated _ j⟩
  obtain ⟨L,_,e,r⟩ := every_rank s q g
  exact budget L e (fun _ _ _ _ u => pow_le_pow_left₀
    (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt u) _) r

end ClockNetwork.MixedReference
