import TorusFluctUnitBase
import TorusOccupationMoment

/-! # Exact polynomial weights on a fixed output occupation -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (law analyze analyze_sum mode analyze_basis)
open AntiWick.Infinite.Occupation (raised raised_analyze_ae)

def slotStep (n : ℕ) := Real.sqrt ((n:ℝ) + 1)

theorem slotStep_nonneg (n : ℕ) : 0 ≤ slotStep n := Real.sqrt_nonneg _

theorem slotStep_sq (n : ℕ) : slotStep n * slotStep n = (n:ℝ) + 1 :=
  Real.mul_self_sqrt (by positivity)

private theorem E_raised_sum (i : AllMode) (n m : ℕ) (x : Space) :
    HasSum (fun μ => raised i (E i n m x) μ • mode (i ::ₘ μ))
      (analyze AllMode ((slotStep n:ℂ) • E i (n+1) m x)) := by
  let y := (slotStep n:ℂ) • E i (n+1) m x
  let g := fun μ : AllOcc => i ::ₘ μ
  have hinj : Function.Injective g := fun _ _ => (Multiset.cons_inj_right i).mp
  have hy (μ : AllOcc) (h : μ ∉ Set.range g) : y μ • mode μ = 0 := by
    obtain ⟨k,r,rfl⟩ := seats_cover i μ
    have hn : k ≠ n + 1 := by
      rintro rfl
      exact h ⟨seat i n r,(seat_succ i n r).symm⟩
    change ((slotStep n:ℂ) * E i (n+1) m x (seat i k r)) • _ = _
    rw [E_coord,if_neg hn,mul_zero,zero_smul]
  refine ((hinj.hasSum_iff hy).mpr (analyze_sum y)).congr_fun fun μ => ?_
  obtain ⟨k,r,rfl⟩ := seats_cover i μ
  change raised i (E i n m x) (seat i k r) • mode (i ::ₘ seat i k r) =
    ((slotStep n:ℂ) * E i (n+1) m x (i ::ₘ seat i k r)) • mode (i ::ₘ seat i k r)
  rw [← seat_succ,raised,count_seat,E_coord,E_coord]
  by_cases hk : k = n
  · subst k
    simp [slotStep]
  simp [hk]

/-- Multiplication by the conjugate coordinate on the analyzed matrix-unit image.
The common almost-everywhere limit is justified in the full countable product. -/
theorem E_raise (i : AllMode) (n m : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, conj (z i) * analyze AllMode (E i n m x) z =
      (slotStep n:ℂ) * analyze AllMode (E i (n+1) m x) z := by
  have h := raised_analyze_ae (E_raised_sum i n m x)
  rw [map_smul] at h
  filter_upwards [h,Lp.coeFn_smul (slotStep n:ℂ) (analyze AllMode (E i (n+1) m x))] with z hz he
  rw [← hz,he]
  rfl

theorem seat_raise (i : AllMode) (n : ℕ) (r : Rest i) :
    ∀ᵐ z ∂law AllMode, conj (z i) * analyze AllMode (basis AllMode (seat i n r)) z =
      (slotStep n:ℂ) * analyze AllMode (basis AllMode (seat i (n+1) r)) z := by
  simpa only [E_basis,if_true] using E_raise i n n (basis AllMode (seat i n r))

def rise (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rise n k * slotStep (n+k)

theorem rise_nonneg (n k : ℕ) : 0 ≤ rise n k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg ih (slotStep_nonneg _)

theorem E_raise_pow (i : AllMode) (n m k : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, conj (z i)^k * analyze AllMode (E i n m x) z =
      (rise n k:ℂ) * analyze AllMode (E i (n+k) m x) z := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    filter_upwards [ih,E_raise i (n+k) m x] with z he hf
    rw [pow_succ',mul_assoc,he,mul_left_comm,hf,rise,Complex.ofReal_mul,mul_assoc,
      Nat.add_assoc]

theorem E_raise_norm (i : AllMode) (n m k : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, ‖z i‖^k * ‖analyze AllMode (E i n m x) z‖ =
      rise n k * ‖analyze AllMode (E i (n+k) m x) z‖ := by
  filter_upwards [E_raise_pow i n m k x] with z hz
  simpa only [norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rise_nonneg n k)] using congrArg norm hz

theorem rise_two (n : ℕ) : rise n 2 = slotStep n * slotStep (n+1) := by simp [rise]

theorem rise_even (n : ℕ) : rise (2*n) 2 = 2 * b n := by
  rw [rise_two,slotStep,slotStep,b,← Real.sqrt_mul (by positivity)]
  push_cast
  rw [show 2*(n:ℝ)+1+1 = 2*n+2 by ring,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem rise_down (n : ℕ) : rise (2*n) 2 = 2 * d (n+1) := by
  rw [rise_even,b,d]
  push_cast
  rw [show 2*((n:ℝ)+1) * (2*(n+1)-1) = (2*n+1)*(2*n+2) by ring]

#print axioms E_raise
#print axioms E_raise_pow
#print axioms E_raise_norm
#print axioms rise_even
#print axioms rise_down

end ADM.Quantum.Osgood.Fluct
