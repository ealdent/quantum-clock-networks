import SliceWeylExtrapolate

/-! # Exact recursion for the energy of a transverse tilt -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Finset Filter
open scoped Topology
set_option maxHeartbeats 500000

def tilt (L : ℕ) (p : ℝ) := Real.sqrt ((L:ℝ)^2 + p^2) - (L:ℝ)

def remnant (m R : ℕ) (p : ℝ) :=
  tilt R p - ∑ i ∈ Finset.range m, 2 * (weights m (spacing m) (i+1) : ℝ) *
    tilt (spacing m / (i+1) * R) p

theorem tilt_nonneg (L : ℕ) (p : ℝ) : 0 ≤ tilt L p := by
  apply sub_nonneg.mpr
  calc
    (L:ℝ) = Real.sqrt ((L:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem tilt_identity (L : ℕ) (p : ℝ) :
    2 * (L:ℝ) * tilt L p + (tilt L p)^2 = p^2 := by
  unfold tilt
  nlinarith only [Real.sq_sqrt (show 0 ≤ (L:ℝ)^2 + p^2 by positivity)]

theorem tilt_bound {L : ℕ} (hl : 0 < L) (p : ℝ) :
    tilt L p ≤ p^2 / (2*(L:ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [tilt_identity L p,sq_nonneg (tilt L p)]

theorem tilt_limit (p : ℝ) : Tendsto (fun L : ℕ => tilt L p) atTop (𝓝 0) := by
  have he : Tendsto (fun L : ℕ => p^2 / (2*(L:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun L => tilt_nonneg L p)
    ((eventually_gt_atTop 0).mono fun _ hl => tilt_bound hl p)

theorem tilt_step (L k : ℕ) (p : ℝ) :
    2 * (L:ℝ) * tilt L p ^ (k+1) = p^2 * tilt L p ^ k - tilt L p ^ (k+2) := by
  rw [pow_add _ k 2,pow_succ]
  linear_combination (tilt L p ^ k) * tilt_identity L p

theorem spacing_factor {m i : ℕ} (hi : i ∈ range m) :
    spacing m / (i+1) * (i+1) = spacing m :=
  Nat.div_mul_cancel (dvd_trans (dvd_mul_right (i+1) 2)
    (spacing_dvd (Nat.succ_pos _) (mem_range.mp hi)))

theorem spacing_pos (m : ℕ) : 0 < spacing m := (Nat.zero_le _).trans_lt (spacing_gt m)

theorem spacing_factor_pos {m i : ℕ} (hi : i ∈ range m) : 0 < spacing m / (i+1) := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := spacing_factor hi
  rw [h,zero_mul] at he
  exact (spacing_pos m).ne he

#print axioms tilt_step
#print axioms tilt_limit
#print axioms spacing_factor
#print axioms spacing_factor_pos
end ADM.Slice.Tidal.Fock.Reserve
