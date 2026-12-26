import Formal.ClockInterveneMenuResolve

/-! With access to every conserving joint test, the only possible stationary input is the total-energy pinching. Membership of this specific matrix is necessary and sufficient for arbitrary preparation constraints. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] {H : A → ℝ}

def jointRecords (H : A → ℝ) (R S : Table A) :=
  ∀ (O : Type) (f : Policy A O), (∀ pre o, Respects H (f pre o)) →
    ∀ (path : List O) (E : Table A), Binary E → Invariant H E →
      (weight (route f [] R path) E).re = (weight (route f [] S path) E).re

/-- Each button is a single binary measurement. -/
def yes (p : Button H) := reply (ask p) false

theorem is_test (p : Button H) : Binary (yes p) ∧ Invariant H (yes p) := by
  have e : diagOne - yes p = reply (ask p) true := by
    funext i j
    simp [yes,reply,sgn]
    ring
  exact ⟨⟨(available p).pos _,e.symm ▸ (available p).pos true⟩,lawful (available p) _⟩

theorem extract_one {R : Table A} (r : State R) (p : Button H) :
    ((2*(weight R (yes p)).re-1:ℝ):ℂ) = weight R (ask p) := by
  have e : ((weight R (yes p)).re:ℂ) = weight R (yes p) := by
    apply conj_eq_iff_re.mp
    simp only [weight,map_sum,map_mul,← entry_symm r.gram,← entry_symm (is_test p).1.yes]
    rw [sum_comm]
  have g : weight R diagOne = 1 := by simpa [weight,total,diagOne] using r.one
  rw [ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_one,e,← g]
  simp only [weight,yes,reply,sgn,Bool.false_eq_true,if_false,one_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem joint_local {R S : Table A} (r : State R) (s : State S)
    (e : ∀ p : Button H, (weight R (yes p)).re = (weight S (yes p)).re) :
    cut H R = cut H S := by
  have h (p : Button H) : ‖weight R (ask p) - weight S (ask p)‖ ≤ (0:ℝ) := by
    rw [← extract_one r,← extract_one s,e,sub_self,norm_zero]
  funext x y
  by_cases g : H x = H y
  · rw [cut,cut,if_pos g,if_pos g]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (one h _ _ g))
  simp [cut,g]

theorem identify {R S : Table A} (r : State R) (s : State S) :
    jointRecords H R S ↔ cut H R = cut H S := by
  constructor
  · intro e
    apply joint_local r s
    intro p
    exact e Unit (fun _ _ => id) (fun _ _ _ => rfl) [] _ (is_test p).1 (is_test p).2
  intro e O f hf path E _ a
  rw [← transcript f hf R path E a,e,transcript f hf S path E a]

def jointFit (C : Table A → Prop) (H : A → ℝ) (R : Table A) :=
  ∃ S, State S ∧ C S ∧ Invariant H S ∧ jointRecords H R S

theorem unique {R S : Table A} (r : State R) (s : State S) (h : Invariant H S) :
    jointRecords H R S ↔ S = cut H R := by
  rw [identify r s,cut_eq h,eq_comm]

theorem membership (C : Table A → Prop) (H : A → ℝ) {R : Table A} (r : State R) :
    jointFit C H R ↔ C (cut H R) := by
  constructor
  · rintro ⟨S,s,c,h,a⟩
    rwa [← (unique r s h).mp a]
  intro c
  exact ⟨_,cut_state H r,c,fixed _ _,(unique r (cut_state H r) (fixed _ _)).mpr rfl⟩
end Menu

end ClockNetwork.Intervene.Visibility
