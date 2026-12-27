import Formal.ClockStorageProbability

/-!
Expand a product by reference energy. The selected components
have exactly those total energies that fall in the test set.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Witness
variable (r : Reference Y) (B : Reservoir.Basis r.law I)
variable (u : X → ℂ) (A : Set ℝ) (x : ℝ)

def piece (i : I) := product u (atom r B i • B.vec i)
def select (i : I) := if (law r B).takes A x i then piece r B u i else 0

omit [Fintype X] in
theorem pieces : ∑ i, piece r B u i = product u r.state := by
  funext z
  have e := congrFun (B.full r.state) z.2
  rw [expand] at e
  simp only [piece,sum_apply,product,Pi.smul_apply,smul_eq_mul,← mul_sum,atom,
    Reservoir.component,e]

omit [Fintype X] in
theorem selected : ∑ i, select r B u A x i = product u (slice r B A x) := by
  funext z
  change _ = u z.1 * (∑ i, keep r B A x i * B.vec i z.2)
  rw [sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [keep,select]
  split
  · rfl
  simp

omit [Fintype X] in
theorem tagged (H : Operator X) (e : Eigen H x u) (i : I) :
    Eigen (joined H r.law) (B.energy i+x) (piece r B u i) := by
  rw [Eigen,piece,Universal.tensor_action,e,map_smul,B.eigen i]
  funext z
  simp only [Pi.add_apply,product,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add]
  ring

end ClockNetwork.Storage
