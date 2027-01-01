import GowdySpectrumGround
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The normalized oscillator ladder in the actual position representation -/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Ladder


def rung : ℕ → Packet
  | 0 => Packet.ground
  | n+1 => (rung n).raise

theorem raising {f g : Packet} {a : ℂ} (e : f.read = a • g.read) :
    f.raise.read = a • g.raise.read := by
  rw [←Packet.read_scale] at e
  simp only [Packet.raise,Packet.read_add,Packet.read_scale,Packet.Q_congr e,
    Packet.D_congr e,Packet.Q_scale,Packet.D,smul_add,smul_comm a (-1:ℂ)]

theorem lower (n : ℕ) :
    (rung (n+1)).lower.read = (2 * ((n:ℂ)+1)) • (rung n).read := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_add,mul_one] using Packet.lift₁
  | succ n ih =>
    rw [rung,ladder_identity,raising ih,Nat.cast_succ]
    rw [rung]
    module

theorem raised_ground (n : ℕ) :
    ⟪(rung 0).read,(rung (n+1)).read⟫_ℂ = 0 := by
  rw [rung,rung,Packet.adjoint,Packet.ground_lower,inner_zero_left]

theorem rung_gram (n m : ℕ) : ⟪(rung n).read,(rung m).read⟫_ℂ =
    if n = m then 2^n * (n.factorial:ℂ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [rung,Packet.ground_norm]
    | succ m => simpa only [Nat.zero_ne_add_one,if_false] using raised_ground m
  | succ n ih =>
    cases m with
    | zero => rw [←inner_conj_symm,raised_ground,map_zero,if_neg (Nat.succ_ne_zero _)]
    | succ m =>
      rw [rung,←Packet.adjoint',lower,inner_smul_right,ih]
      by_cases h : n = m
      · subst m
        simp only [if_true,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
        ring
      · rw [if_neg h,if_neg (mt Nat.succ.inj h),mul_zero]

def factor (n : ℕ) := (Real.sqrt (2^n * (n.factorial:ℝ)))⁻¹

theorem factor_zero : factor 0 = 1 := by simp [factor]

theorem factor_sq (n : ℕ) : factor n ^ 2 = (2^n * (n.factorial:ℝ))⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt (by positivity)]

def normalized (n : ℕ) := Packet.scale (factor n:ℂ) (rung n)
def basis (n : ℕ) : H := (normalized n).read

theorem basis_eq (n : ℕ) : basis n = (factor n:ℂ) • (rung n).read := Packet.read_scale _ _

theorem basis_zero : basis 0 = Weyl.vacuum := by
  rw [basis_eq,factor_zero,rung,Complex.ofReal_one,one_smul,Packet.ground_read]

theorem orthonormal : Orthonormal ℂ basis := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [basis_eq,basis_eq,inner_smul_left,inner_smul_right,Complex.conj_ofReal,rung_gram]
  by_cases h : n = m
  · subst m
    simp only [if_true]
    rw [← mul_assoc,←sq,←Complex.ofReal_pow,factor_sq]
    push_cast
    exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  · simp only [if_neg h,mul_zero]

theorem eigen (F : Form) (n : ℕ) : Packet.energy (diagonal F) (normalized n) =
    ((frequency F:ℂ) * (2 * n + 1)) • basis n := by
  have he : (rung n).lower.raise.read = (2 * (n:ℂ)) • (rung n).read := by
    cases n with
    | zero =>
      rw [rung,Nat.cast_zero,mul_zero,zero_smul]
      have h0 : Packet.ground.lower.read = (0:ℂ) • Packet.ground.read := by
        rw [Packet.ground_lower,zero_smul]
      rw [raising h0,zero_smul]
    | succ n =>
      rw [raising (lower n),Nat.cast_succ,rung]
  rw [Packet.energy_normal,diagonal_mean,diagonal_pair,map_zero,zero_div,zero_smul,
    zero_smul,add_zero,add_zero,basis_eq,normalized,raising (Packet.lower_scale _ _),
    he,Packet.read_scale]
  module

theorem rung_overlap (n : ℕ) (q p : ℝ) :
    ⟪(rung n).read,W q p Weyl.vacuum⟫_ℂ =
      label q p ^ n * ⟪Weyl.vacuum,W q p Weyl.vacuum⟫_ℂ := by
  induction n with
  | zero => rw [rung,Packet.ground_read,pow_zero,one_mul]
  | succ n ih =>
    rw [rung,←Packet.read_atom,←Packet.adjoint',Packet.eigen,inner_smul_right,
      Packet.read_atom,ih,pow_succ]
    ring

theorem basis_overlap (n : ℕ) (q p : ℝ) :
    ⟪basis n,W q p Weyl.vacuum⟫_ℂ =
      (factor n:ℂ) * (label q p ^ n * ⟪Weyl.vacuum,W q p Weyl.vacuum⟫_ℂ) := by
  rw [basis_eq,inner_smul_left,Complex.conj_ofReal,rung_overlap]

#print axioms orthonormal
#print axioms eigen
#print axioms basis_overlap
end Ladder
end ADM.Gowdy.Operator.Spectrum
