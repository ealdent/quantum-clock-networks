import Formal.ClockBandClockSource

/-!
Synthesize arbitrary amplitudes in the span of the
Fourier packets. The state acts by 1/r on each occupied
mode and its range has dimension at most r.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}


def packet (d : ℕ) (c : Fin r → ℂ) := ∑ m : Fin r, c m • atom d m.val

theorem linear (v : Site d → ℂ) (r : ℕ) :
    op (band d r) v = packet d (fun m : Fin r =>
      (amount d r : ℂ) * dot (atom d m.val) v) := by
  funext i
  simp only [BinarySign.apply,band,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,packet,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,dot,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eigen (h : r ≤ d) (k : Fin r) :
    op (band d r) (atom d k.val) = (r:ℂ)⁻¹ • atom d k.val := by
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have v : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (k.isLt.trans_le h)).ne'
  rw [linear,packet,sum_eq_single_of_mem k (mem_univ _)]
  · rw [orthogonal (k.isLt.trans_le h) (k.isLt.trans_le h),if_pos rfl]
    congr 1
    unfold amount
    push_cast
    field_simp
  intro l _ e
  rw [orthogonal (l.isLt.trans_le h) (k.isLt.trans_le h),
    if_neg (fun g => e (Fin.ext g)),mul_zero,zero_smul]

theorem realize (h : r ≤ d) (c : Fin r → ℂ) :
    op (band d r) ((r:ℂ) • packet d c) = packet d c := by
  rw [map_smul,packet,map_sum,smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have u : (r:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  rw [map_smul,eigen h,smul_comm (r:ℂ) (c k),smul_smul (r:ℂ),mul_inv_cancel₀ u,one_smul]

theorem upper (d r : ℕ) : (band d r).rank ≤ r := by
  let P : (Fin r → ℂ) →ₗ[ℂ] (Site d → ℂ) :=
    { toFun := packet d
      map_add' := fun _ _ => by simp [packet,add_smul,sum_add_distrib]
      map_smul' := fun _ _ => by simp [packet,smul_sum,mul_smul] }
  have g : LinearMap.range (op (band d r)) ≤ LinearMap.range P := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(linear v r).symm⟩
  have p := (Submodule.finrank_mono g).trans P.finrank_range_le
  rw [Module.finrank_pi,Fintype.card_fin] at p
  exact p

end ClockNetwork.BandClock
