import Formal.ClockWitnessCancellation
import Formal.ClockWitnessMatched

/-!
Exact decomposition of the total squared energy error.
The memory contributes its own squared error and a separate
nonnegative cost for correlating with the common reading.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (F : Operator (X × X)) (A B : Family (ZMod d) X) (E δ : ℝ)

def Ladder := ∀ p, Eigen F (E + shift p.1 p.2 * δ) ((grid A B).vec p)
def penalty (w : Tags d Y) := ∑ q, cost q * weight (change w q)
def memoryError (H : Operator Y) (e : ℝ) (w : Tags d Y) := ∑ t, error H e (w t)

theorem penalty_nn (w : Tags d Y) : 0 ≤ penalty w :=
  sum_nonneg fun q _ => mul_nonneg (cost_nn q) (weight_nn _)

theorem memory_nonnegative (H : Operator Y) (e : ℝ) (w : Tags d Y) :
    0 ≤ memoryError H e w := sum_nonneg fun _ _ => error_nn ..

theorem error_mass (H : Operator Y) (e : ℝ) (w : Tags d Y) :
    memoryError H e (change w) = memoryError H e w := by
  have h (q : ZMod d) :
      miss H e (change w q) = change (fun t => miss H e (w t)) q := by
    rw [miss,change,change,expand_eq,expand_eq,map_sum,smul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_comm (e:ℂ),miss,smul_sub]
  simp only [memoryError,error,h]
  exact fourier_mass (fun t => miss H e (w t))

theorem group (f : ZMod d → ZMod d → ℝ) : ∑ i, ∑ j, f i j = ∑ q, ∑ i, f i (i-q) := by
  rw [sum_comm (f:=fun q i => f i (i-q))]
  exact sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.subLeft i) (f i)).symm

theorem variance (h : Ladder F A B E δ) (H : Operator Y) (e : ℝ) (w : Tags d Y) :
    error (joined F H) (E+e) (state A B w) =
      memoryError H e w + δ^2 * penalty w := by
  rw [energy_form,sum_error _ _ _ _ _ _ h,Fintype.sum_prod_type,group]
  have k (i q : ZMod d) : block w (i,i-q) = amp d • change w q := by
    simp [block]
  simp only [k,add_sub_add_left_eq_sub,average_error,sum_add_distrib,← mul_sum]
  rw [← error_mass H e w];rfl

end ClockNetwork.Witness
