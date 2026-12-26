import Formal.ClockEventHalves

/-!
Conservation up to the same tolerance for every
subset of the reported outcomes. Direct reading
of the two input labels gives the upper threshold.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
def grouped := (∑ p, M p) = 1 ∧ ∀ S : Finset (Choice d), usable L (∑ p ∈ S, M p) ε
def charge := 2 * |L.a| * Real.sqrt (peak d)
def flag (S : Finset (Choice d)) (p : Choice d) : ℝ := if p ∈ S then 1 else 0

theorem charge_nn : 0 ≤ charge L := by unfold charge; positivity
theorem charge_sq : charge L ^ 2 = L.a^2*(4*peak d) := by
  rw [charge,mul_pow,mul_pow,sq_abs,Real.sq_sqrt peak_nonneg]
  ring

theorem group_single (m : grouped L M ε) : accepted L M ε :=
  ⟨fun p => by simpa using m.2 {p},m.1⟩

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem group_labels (S : Finset (Choice d)) :
    (∑ p ∈ S, labels X Y p) = dialTest (flag S) X Y := by
  apply LinearMap.ext
  intro u
  funext t
  simp [LinearMap.sum_apply,sum_apply,label_action,test_value,flag]
  split <;> simp

theorem group_bound (f : Choice d → ℝ) (v : bit f) (k : charge L ≤ ε) :
    usable L (dialTest f X Y) ε := by
  have s : lines f (peak d) := fun _ _ _ => variance_bound _ (fun _ => v _) _
  have a := (pow_le_pow_left₀ (charge_nn L) k 2)
  rw [charge_sq] at a
  have w : ∀ q, f q ∈ Set.Icc (0:ℝ) 1 := by
    intro q
    rcases v q with h|h <;> simp [h]
  refine ⟨test_effect _ w,test_sharp _ _,fun u => ?_⟩
  exact (lift_bound L f _ (fun l z => every_slice f z s l) u).trans
    (mul_le_mul_of_nonneg_right a (weight_nn _))

theorem direct (k : charge L ≤ ε) : grouped L (labels X Y) ε := by
  refine ⟨exhaustive,fun S => ?_⟩
  rw [group_labels]
  exact group_bound L ε _ (fun q => by rw [flag];split <;> simp) k

include h in
theorem direct_success : success L r (labels X Y) = 1 := by
  have e (p : Choice d) : prob L r (labels X Y) p p = 1 := by
    simpa only [if_true] using Universal.perfect L p p r h
  rw [success]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,all_real,mul_one]
  exact div_self (by have := pos_d (d:=d);positivity)

end ClockNetwork.Event
