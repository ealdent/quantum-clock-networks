import Formal.ClockInterveneMenuLocal

/-! For two separated observers, the agreement rates alone recover every locally accessible density matrix entry to within twice the largest probability error. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable {H : A → ℝ} {K : B → ℝ}

theorem hermitian {U : Table A} (u : Available H U) (x y : A) :
    U y x = conj (U x y) := by
  have g := entry_symm (u.pos false) y x
  simp only [reply,sgn,Bool.false_eq_true,if_false,one_mul,map_div₀,map_add,map_ofNat] at g
  have e : conj (diagOne x y) = diagOne y x := by simp [diagOne,eq_comm]
  rw [e] at g
  linear_combination (norm := ring) 2 * g

variable [Fintype A] [Fintype B]

def rate (R : Table (A × B)) (p : Button H) (q : Button K) :=
  agree R (ask p) (ask q)

theorem observable {R : Table (A × B)} (s : State R) (p : Button H) (q : Button K) :
    ((2*(rate R p q)-1:ℝ):ℂ) = weight R (tensor (ask p) (ask q)) := by
  have h : conj (weight R (tensor (ask p) (ask q))) = weight R (tensor (ask p) (ask q)) := by
    simp only [weight,map_sum,map_mul,← entry_symm s.gram,tensor,withProgram,
      ← hermitian (available p),← hermitian (available q)]
    rw [sum_comm]
  rw [rate,chance s]
  convert conj_eq_iff_re.mp h using 2
  ring

def within (H : A → ℝ) (K : B → ℝ) (R S : Table (A × B)) (ε : ℝ) :=
  ∀ (p : Button H) (q : Button K), |rate R p q - rate S p q| ≤ ε

theorem entries {R S : Table (A × B)} (r : State R) (s : State S)
    {ε : ℝ} (h : within H K R S ε) (x y : A × B)
    (a : H x.1 = H y.1) (b : K x.2 = K y.2) : ‖R x y - S x y‖ ≤ 2*ε := by
  have z (p : Button H) (q : Button K) :
      ‖weight R (tensor (ask p) (ask q)) - weight S (tensor (ask p) (ask q))‖ ≤ 2*ε := by
    rw [← observable r,← observable s,← ofReal_sub,norm_real,Real.norm_eq_abs,
      sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (h p q) (by norm_num)
  apply one (R := fun i j => R (x.1,i) (y.1,j)) (S := fun i j => S (x.1,i) (y.1,j)) _ x.2 y.2 b
  intro q
  apply one (R := fun i j => weight (fun k l => R (i,k) (j,l)) (ask q))
    (S := fun i j => weight (fun k l => S (i,k) (j,l)) (ask q)) _ x.1 y.1 a
  intro p
  rw [← expand,← expand]
  exact z p q
end Menu

end ClockNetwork.Intervene.Visibility
