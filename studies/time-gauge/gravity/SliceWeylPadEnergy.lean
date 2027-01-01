import SliceWeylPadBase

/-! # Signed energy differences from positive multiplicities -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

namespace Pad

theorem copies_energy (L : ℕ) (j : Fin 3) (w n : ℤ) (active : Prop) [Decidable active] :
    energy (copies L j w n active) =
      |(w:ℝ)| * (2*L + 2*Real.sqrt ((L:ℝ)^2 + (entry w n active:ℝ)^2)) := by
  have he (q : ℤ) : energy (pair L j q) = L + Real.sqrt ((L:ℝ)^2 + (q:ℝ)^2) :=
    pair_total L j q
  simp only [copies,map_nsmul,map_add,he,Int.cast_neg,neg_sq,nsmul_eq_mul,Nat.cast_natAbs,
    Int.cast_abs]
  ring

/-- Reversing the baseline choice on a selected letter realizes a signed
coefficient using a nonnegative number of ordinary on-shell quanta. -/
theorem copies_difference (L : ℕ) (j : Fin 3) (w n : ℤ) {active : Prop}
    [Decidable active] (h : active) :
    energy (copies L j w n False) - energy (copies L j w n active) =
      2*(w:ℝ)*(Real.sqrt ((L:ℝ)^2+(n:ℝ)^2) - L) := by
  rw [copies_energy,copies_energy]
  by_cases hw : 0 ≤ w
  · rw [abs_of_nonneg (by exact_mod_cast hw : (0:ℝ) ≤ w)]
    simp only [entry,if_pos h,if_pos hw,↓reduceIte,Int.cast_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (by positivity : (0:ℝ) ≤ L)]
    ring
  · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hw) : (w:ℝ) < 0)]
    simp only [entry,if_pos h,if_neg hw,↓reduceIte,Int.cast_zero,
      zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (by positivity : (0:ℝ) ≤ L)]
    ring

theorem copies_unchanged (L : ℕ) (j : Fin 3) (w n : ℤ) {active : Prop}
    [Decidable active] (h : ¬active) :
    copies L j w n False = copies L j w n active := by
  simp only [copies,entry,if_neg h,↓reduceIte]

end Pad

theorem pad_total (m R : ℕ) {s : Finset Momentum} {P : Momentum} (hP : P ∈ s) :
    total (pad m R s P) = basePad m R s - padCorrection m R P := by
  suffices h : basePad m R s - total (pad m R s P) = padCorrection m R P by
    linarith only [h]
  change Pad.energy (Pad.blocks m R s (fun _ => False)) -
    Pad.energy (Pad.blocks m R s (fun D => D = P)) = _
  simp only [Pad.blocks,map_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem P hP]
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Pad.copies_difference _ _ _ _ rfl
  · intro D _ hD
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      sub_eq_zero.mpr (congrArg Pad.energy (Pad.copies_unchanged _ _ _ _ hD))

#print axioms Pad.copies_energy
#print axioms Pad.copies_difference
#print axioms pad_total
end ADM.Slice.Tidal.Fock.Reserve
