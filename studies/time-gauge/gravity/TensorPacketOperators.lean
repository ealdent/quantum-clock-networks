import OrderTensorBase

/-! # The three remaining operators after removing the volume and curvature phases

The kinetic operator is the proper-lapse ADM operator. Commuting it
through the formal exponential is done on polynomial coefficients. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Finset
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable (c : ℝ) (N : R)

def lin : Op := (Complex.I * (c:ℂ)) • br (gravK N) (mult metric.v)

def pairOp : Op := M (pairAt N (correction c 0) (correction c 0))

def crossOp : Op := Complex.I • br (gravK N) (M (correction c 0))

def linearSource (i : ℕ) : Integrated := (2*c) • pairAt N volume (tail c i)
def mixedSource (i : ℕ) : Integrated := (2:ℝ) • pairAt N (correction c 0) (tail c i)
def squareSource : ℕ → Integrated := HJExp.energy (tail c) (pairAt N) volume 0

private theorem no_first (a : Integrated) :
    HJExp.br (gravK N) (M a) seed =
      (-2 * Complex.I * ((0:ℝ):ℂ)) • M (pairAt N volume a) seed := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [M_label,Complex.ofReal_zero,mul_zero,zero_smul]
  exact gravK_mul N a

private theorem two (a b : Integrated) :
    HJExp.br (HJExp.br (gravK N) (M a)) (M b) = (-2:ℂ) • M (pairAt N a b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  rw [pairAt_label,M_label,M_label,M_label]
  exact gravK_double N a b

theorem packet_kinetic (n : ℕ) :
    gravK N (packet c n) = ∑ i ∈ antidiagonal n,
      M (squareSource c N i.1) (packet c i.2) :=
  HJExp.hamiltonian M seed (tail c) (gravK N) (pairAt N) volume 0 M_comm
    (gravK_seed N) (no_first N) (two N) n

private theorem comm (u : Integrated) (n : ℕ) :
    br (gravK N) (M u) (packet c (n+1)) =
      (-2*Complex.I) • ∑ i ∈ antidiagonal n, M (pairAt N u (tail c i.1)) (packet c i.2) := by
  have e := HJExp.commutator M seed (tail c) (gravK N) (pairAt N) volume 0 M_comm
    (no_first N) (two N) u n
  rw [Complex.ofReal_zero,mul_zero,zero_smul,zero_add] at e
  exact e

private theorem packet_response (d : ℝ) (u : Integrated) (n : ℕ) :
    ((Complex.I * (d:ℂ)) • br (gravK N) (M u)) (packet c (n+1)) =
      ∑ i ∈ antidiagonal n, M ((2*d) • pairAt N u (tail c i.1)) (packet c i.2) := by
  have cast (r : ℝ) (A : Op) : r • A = (r:ℂ) • A := by
    rw [show (r:ℂ) = r • (1:ℂ) by rw [Complex.real_smul,mul_one],smul_one_smul]
  have e : Complex.I * (d:ℂ) * (-2*Complex.I) = ((2*d:ℝ):ℂ) := by
    push_cast
    rw [show Complex.I * (d:ℂ) * (-2*Complex.I) = -2*d*(Complex.I*Complex.I) by ring,
      Complex.I_mul_I]
    ring
  rw [LinearMap.smul_apply,comm,smul_smul,e,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,cast,LinearMap.smul_apply]

theorem packet_linear (n : ℕ) : lin c N (packet c (n+1)) =
    ∑ i ∈ antidiagonal n, M (linearSource c N i.1) (packet c i.2) := by
  have e := packet_response c N c volume n
  rw [volume,M_label] at e
  exact e

theorem packet_cross (n : ℕ) : crossOp c N (packet c (n+1)) =
    ∑ i ∈ antidiagonal n, M (mixedSource c N i.1) (packet c i.2) := by
  have e := packet_response c N 1 (correction c 0) n
  simp only [Complex.ofReal_one,mul_one] at e
  exact e

#print axioms packet_kinetic
#print axioms packet_linear
#print axioms packet_cross
end ADM.Quantum.Response.Order.TensorSeries
