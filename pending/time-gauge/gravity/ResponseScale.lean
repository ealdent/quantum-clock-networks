import ResponseMomenta
import ResponseKernel

/-! # Exact joint scaling of the two blocks of the Lorentzian symbol -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem path_nu (z : Q) (t : ℝ) : nu (path z t) = Real.exp (-t) • nu z := by
  have h : (Real.exp (-t) • nu z) * sigma (path z t) = 1 := by
    rw [path_sigma,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,one_smul,nu_sigma]
  calc
    _ = nu (path z t) * ((Real.exp (-t) • nu z) * sigma (path z t)) := by rw [h,mul_one]
    _ = _ := by rw [mul_left_comm,nu_sigma,mul_one]

theorem lower_transfer (c : ℝ) (A B : Tensor R) :
    both (c • A) B = c • both A (c • B) := by
  funext i j
  simp only [both,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]

theorem trace_transfer (c : ℝ) (A B : Tensor R) : pair (c • A) B = pair A (c • B) := by
  simp only [pair,Pi.smul_apply,smul_mul_assoc,mul_smul_comm]

theorem trace_scale (c : ℝ) (A B : Tensor R) : pair A (c • B) = c • pair A B := by
  simp only [pair,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem symbol_transfer (z : Q) (t : ℝ) (P S : Tensor R) :
    pair P (Symbol.K (g (path z t)) S) =
      pair (Real.exp (4/3*t) • P) (Symbol.K (g z) (Real.exp (4/3*t) • S)) := by
  have e (x : ℝ) (a : R) (q : Tensor R) : x • (a • q) = a • (x • q) := by
    funext i j
    exact (mul_smul_comm x a (q i j)).symm
  rw [Symbol.K,Symbol.K,path_q,lower_transfer,trace_transfer,trace_transfer,smul_sub,e]

def gravPair (z : Q) (r : R) (p q : Fields J) : R :=
  r * nu z ^ 3 * pair (unpack p).1 (Symbol.K (g z) (unpack q).1)

def matterPair (z : Q) (r : R) (p q : Fields J) : R :=
  p none * (region.read z (coefficient r) * q none)

theorem normal_pair (z : Q) (r : R) (p q : Fields J) :
    pairing p ((kernel (r * region.read z Half.factor)).A z q) =
      avg (gravPair z r p q + matterPair z r p q) := by
  rw [kernel_A,pairing_unpack,unpack_pack,Symbol.test,Symbol.contract,Symbol.A_eq,pair_mul]
  change avg (_ + (p none) * (r * nu z * half R * (g z).w * q none)) = _
  simp only [matterPair,gravPair,coefficient_read,← nu_sq,← show ∀ z, nu z =
    region.read z Half.factor from fun _ => rfl]
  congr 1
  ring

#print axioms path_nu
#print axioms lower_transfer
#print axioms trace_transfer
#print axioms symbol_transfer
#print axioms normal_pair

end ADM.Quantum.Response
