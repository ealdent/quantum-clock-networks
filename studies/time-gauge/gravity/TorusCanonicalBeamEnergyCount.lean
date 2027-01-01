import TorusCanonicalBeamEnergyCCR

/-! # Exact shift of the occupation weights on the two excited modes -/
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
open ADM.Slice.WaveSharp.Particles (amp amp_norm inj absent mass_sum)
variable {δ : ℝ} {p : Profile δ} {b : Slot} (S : Scan p b)

theorem Scan.beam_recursion (R : ℝ) (k : Momentum) (μ : Fock.Occ) :
    ((μ.count k:ℝ)+1) * ‖incl (S.beam R) (k ::ₘ μ)‖^2 =
      (R^2 * ‖S.driver (Fock.code.symm k)‖^2) * ‖incl (S.beam R) μ‖^2 := by
  have h := congrArg (fun z : ℂ => ‖z‖^2)
    (Displacement.annihilate S.summable_driver S.driver_zero R k μ)
  simp only [norm_mul,mul_pow,amp_norm,Nat.cast_add,Nat.cast_one,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,one_mul] at h
  exact h

theorem Scan.beam_supported (R : ℝ) {μ : Fock.Occ} (hμ : incl (S.beam R) μ ≠ 0)
    (k : Momentum) (hk : k ∈ μ) :
    k = Fock.code S.first.mode ∨ k = Fock.code S.second.mode := by
  by_contra! hn
  have hd : S.driver (Fock.code.symm k) = 0 := by
    simp [Scan.driver,Fock.code.symm_apply_eq,hn.1,hn.2]
  have h := S.beam_recursion R k (μ.erase k)
  rw [Multiset.cons_erase hk,hd,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at h
  exact (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hμ))).ne' h

theorem Scan.beam_mass (R : ℝ) :
    HasSum (fun μ => ‖incl (S.beam R) μ‖^2) 1 := by
  simpa only [incl.norm_map,S.beam_unit,one_pow] using ADM.Slice.WaveSharp.Particles.mass_sum (incl (S.beam R))

theorem Scan.beam_shift (R : ℝ) {k : Momentum}
    (hk : k = Fock.code S.first.mode ∨ k = Fock.code S.second.mode)
    {f : Fock.Occ → ℝ} {x : ℝ}
    (hf : HasSum (fun μ => f (k ::ₘ μ) * ‖incl (S.beam R) μ‖^2) x) :
    HasSum (fun μ => f μ * (μ.count k:ℝ) * ‖incl (S.beam R) μ‖^2) (R^2/9 * x) := by
  have hd : S.driver (Fock.code.symm k) = -Complex.I/3 := by
    rcases hk with rfl|rfl <;> simp [Scan.driver,S.distinct,S.distinct.symm]
  have hn : ‖S.driver (Fock.code.symm k)‖^2 = 1/9 := by
    rw [hd,norm_div,norm_neg,Complex.norm_I]
    norm_num
  refine ((inj k).hasSum_iff (fun μ hμ => ?_)).mp ?_
  · simp [absent _ _ hμ]
  · refine (hf.mul_left (R^2/9)).congr_fun fun μ => ?_
    simp only [Function.comp_apply,Multiset.count_cons_self,Nat.cast_add,Nat.cast_one]
    rw [mul_assoc (f _),S.beam_recursion,hn]
    ring

#print axioms Scan.beam_recursion
#print axioms Scan.beam_supported
#print axioms Scan.beam_shift
end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
