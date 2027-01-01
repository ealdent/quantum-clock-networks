import ExpandingWords
import HJVolumeSeries

/-! # One common sequence of admissible polynomial inputs for the full exponential -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology
open HJ.VolumeSeries (coeff coeff_sum coeff_expand)

namespace Taylor

structure Phase where
  op : Op
  value : Q → ℂ
  mult : ∀ (p : Wave) (z : Q), (op p).val z = value z * p.val z

variable (F : Phase) (A : Op) (p : Wave) (z : Q)

def term (n : ℕ) : Wave := coeff 1 n • (F.op ^ n) p
def cutoff (k : ℕ) : Wave := ∑ n ∈ Finset.range k, term F p n

def transform (F A : Op) : Op := A + br A F + (1/2:ℂ) • br (br A F) F

theorem pow_value (n : ℕ) : ((F.op^n) p).val z = (F.value z)^n * p.val z := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Module.End.one_apply,one_mul]
  | succ n ih => rw [pow_succ',Module.End.mul_apply,F.mult,ih,pow_succ',mul_assoc]

theorem limit : Tendsto (fun n => (cutoff F p n).val z) atTop
    (𝓝 (Complex.exp (F.value z) * p.val z)) := by
  have h := ((coeff_sum (F.value z)).mul_right (p.val z)).tendsto_sum_nat
  simp only [cutoff,term,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,pow_value,← mul_assoc,VolumeSeries.coeff_mul,one_mul]
  exact h

theorem step : (A (F.op p)).val z = F.value z * (A p).val z + (br A F.op p).val z := by
  rw [br_apply,Submodule.coe_sub,Pi.sub_apply,F.mult]
  ring

theorem expansion (h : br (br (br A F.op) F.op) F.op = 0) (n : ℕ) :
    (A ((F.op^(n+2)) p)).val z =
      F.value z^(n+2) * (A p).val z +
      ((n:ℂ)+2) * F.value z^(n+1) * (br A F.op p).val z +
      ((n:ℂ)+2)*((n:ℂ)+1)/2 * F.value z^n * (br (br A F.op) F.op p).val z := by
  induction n generalizing p with
  | zero =>
    rw [pow_two,Module.End.mul_apply,step,step,step]
    push_cast
    ring
  | succ n ih =>
    rw [pow_succ F.op (n+2),Module.End.mul_apply,ih,step,step,step,h,LinearMap.zero_apply,
      Submodule.coe_zero,Pi.zero_apply]
    push_cast
    ring

theorem term_expand (h : br (br (br A F.op) F.op) F.op = 0) (n : ℕ) :
    A (term F p (n+2)) =
      term F (A p) (n+2) + term F (br A F.op p) (n+1) +
      (1/2:ℂ) • term F (br (br A F.op) F.op p) n := by
  apply Subtype.ext
  funext z
  simp only [term,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,Submodule.coe_add,
    Pi.add_apply,smul_eq_mul,expansion F A p z h,pow_value]
  rw [coeff_expand,← VolumeSeries.coeff_mul,← VolumeSeries.coeff_mul,← VolumeSeries.coeff_mul]
  ring

#print axioms pow_value
#print axioms limit
#print axioms expansion
#print axioms term_expand
end Taylor

end ADM.Quantum.Response
