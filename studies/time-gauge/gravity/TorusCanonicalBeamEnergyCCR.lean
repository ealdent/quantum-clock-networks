import TorusCanonicalBeam

/-! # Annihilation on the coefficients of the radiative exponential -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (GroupLaw)
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.Tidal (Slot)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Smear (Profile)
open ADM.Slice.Tidal.Scalar (omega)
open Fock (incl embed ground total flow code)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

namespace Displacement
open ADM.Slice.WaveSharp.Particles

private theorem lower_trunc {s : Finset Momentum} {k : Momentum} (hk : k ∈ s)
    (a : Momentum → ℂ) :
    lower k * trunc s a = trunc s a * lower k + a k • (1:Op) := by
  have hd : lower k * death s a = death s a * lower k := by
    rw [death,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_smul_comm,smul_mul_assoc,l_l]
  have hb : lower k * birth s a = birth s a * lower k + a k • (1:Op) := by
    rw [birth,Finset.mul_sum,Finset.sum_mul,← Finset.sum_ite_eq_of_mem s k
      (fun l => a l • (1:Op)) hk,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm,smul_mul_assoc]
    split
    · subst l
      rw [l_r,smul_add]
    · rename_i h
      rw [l_r_ne h,add_zero]
  rw [trunc,mul_add,add_mul,hd,hb,add_right_comm]

/-- The commutator on the finite-particle domain. Only scalar entries of
the unbounded lowering map are passed to the limit. -/
theorem lower_field (k : Momentum) {a : Momentum → ℂ}
    (ha : Summable (fun l => ‖a l‖^2)) (x : Fock.D) :
    lower k (field a ha x) = field a ha (lower k x) + a k • x := by
  apply val_ext
  intro μ
  rw [lower_apply,map_add,map_smul,lp.coeFn_add,Pi.add_apply]
  have h₁ := ((eval_continuous (k ::ₘ μ)).tendsto _).comp (field_limit ha x)
  have h₂ := ((eval_continuous μ).tendsto _).comp (field_limit ha (lower k x))
  refine tendsto_nhds_unique (h₁.const_mul _) ((h₂.add_const _).congr' ?_)
  filter_upwards [eventually_ge_atTop ({k} : Finset Momentum)] with s hs
  have h := DFunLike.congr_fun (lower_trunc (hs (Finset.mem_singleton_self k)) a) x
  rw [Module.End.mul_apply,LinearMap.add_apply,Module.End.mul_apply,
    LinearMap.smul_apply,Module.End.one_apply] at h
  have he := congrArg (fun y : Fock.D => j y μ) h
  dsimp only at he ⊢
  rw [lower_apply,map_add,map_smul,lp.coeFn_add,Pi.add_apply] at he
  exact he.symm

variable {a : Fock.Mode → ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

theorem lower_power (k : Momentum) (n : ℕ) :
    lower k (Fock.vector ((Fock.radiation a ha h0 ^ (n+1)) ground)) =
      (((n+1:ℕ):ℂ)*Fock.reindex a k) • Fock.vector ((Fock.radiation a ha h0 ^ n) ground) := by
  induction n with
  | zero =>
    rw [pow_zero,Module.End.one_apply,pow_one,Fock.radiation_apply,Fock.field,
      lower_field,show Fock.vector ground = vacuum from rfl,vacuum_zero,map_zero,zero_add]
    simp
  | succ n ih =>
    rw [pow_succ' _ (n+1),Module.End.mul_apply,Fock.radiation_apply,Fock.field,
      lower_field,ih,map_smul,← Fock.field,← Fock.radiation_apply ha h0,← Module.End.mul_apply,
      ← pow_succ',← add_smul] <;> try assumption
    congr 1
    push_cast
    ring

open Fock.Pulse (coefficient U_series)

theorem entry_series (R : ℝ) (μ : Fock.Occ) :
    HasSum (fun n : ℕ => coefficient (Complex.I*R) n *
      j (Fock.vector ((Fock.radiation a ha h0 ^ n) ground)) μ)
      (incl (Fock.Pulse.U a ha h0 R (embed ground)) μ) := by
  have hs := (innerSL ℂ (AntiWick.basis Momentum μ)).hasSum
    (incl.toContinuousLinearMap.hasSum (U_series ha h0 R ground))
  simp only [innerSL_apply,map_smul,AntiWick.basis_left] at hs
  exact hs

/-- Exact coefficient recurrence on the full coherent state. Neither a
truncated pulse nor an extra assumption on its graph domain is needed. -/
theorem annihilate (R : ℝ) (k : Momentum) (μ : Fock.Occ) :
    amp (μ.count k+1) * incl (Fock.Pulse.U a ha h0 R (embed ground)) (k ::ₘ μ) =
      (Complex.I * R * Fock.reindex a k) * incl (Fock.Pulse.U a ha h0 R (embed ground)) μ := by
  have hs := (hasSum_nat_add_iff' 1).mpr
    ((entry_series ha h0 R (k ::ₘ μ)).mul_left (amp (μ.count k+1)))
  rw [Finset.sum_range_one,pow_zero,Module.End.one_apply,show Fock.vector ground = vacuum from rfl,
    vacuum,ket_coeff,if_neg (show k ::ₘ μ ≠ 0 from Multiset.cons_ne_zero),mul_zero,mul_zero,sub_zero] at hs
  refine hs.unique (((entry_series ha h0 R μ).mul_left
    (Complex.I * R * Fock.reindex a k)).congr_fun fun n => ?_)
  rw [mul_left_comm (amp _),← lower_apply,lower_power ha h0,map_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,Fock.Pulse.Exchange.step]
  ring

#print axioms annihilate
#print axioms lower_field
#print axioms lower_power
end Displacement
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
