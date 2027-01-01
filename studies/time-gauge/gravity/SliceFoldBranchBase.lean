import SliceFold
import SliceHardyBoostApprox

/-! # Finite strings of time translations and fixed scalar multipliers -/
noncomputable section
namespace ADM.Slice.Fold
open MeasureTheory Filter Shift Pair
open Gowdy.Weyl (W phase phase_norm phase_add phase_zero fourier)
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- Single-time matrix elements agree exactly on the right-moving subspace,
even when the measured operator does not preserve that subspace. -/
theorem one_read (t : ℝ) (A : Op H) (x y : Hardy.Space) :
    ⟪flow t (Hardy.embed x),A (flow t (Hardy.embed y))⟫_ℂ =
      ⟪Hardy.flow t x,compress Hardy.embed A (Hardy.flow t y)⟫_ℂ := by
  rw [right,right,compress_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem project_norm (x : H) : ‖project x‖ ≤ ‖x‖ := by
  change ‖Hardy.embed ((Hardy.embed.toContinuousLinearMap†) x)‖ ≤ _
  rw [Hardy.embed.norm_map]
  refine ((Hardy.embed.toContinuousLinearMap†).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) Hardy.embed.norm_toContinuousLinearMap_le

theorem flow_norm (t : ℝ) (x : H) : ‖flow t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),group.inner,inner_self_eq_norm_sq]

theorem flow_gap (t : ℝ) (x : H) : ‖flow t x - U t x‖ ≤ 2 * ‖x - project x‖ := by
  rw [flow_apply,add_comm,add_sub_assoc,← map_sub,← neg_sub x, map_neg,← sub_eq_add_neg,two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map])

theorem shift_boost (t a : ℝ) (x : H) :
    U t (W 0 a x) = phase (-t*a) • W 0 a (U t x) := by
  apply Lp.ext
  filter_upwards [U_ae t (W 0 a x), Lp.coeFn_smul (phase (-t*a)) (W 0 a (U t x)),
    Gowdy.Weyl.shift_ae t (Gowdy.Weyl.W_ae 0 a x),Gowdy.Weyl.W_ae 0 a (U t x),
    U_ae t x] with r hs hm hw hu hv
  change W 0 a x (r-t) = Gowdy.Weyl.action 0 a x (r-t) at hw
  rw [hs,hm,Pi.smul_apply,smul_eq_mul,hw,hu]
  simp only [Gowdy.Weyl.action,zero_div,sub_zero,hv,← mul_assoc,← phase_add]
  rw [show a*(r-t) = -t*a+a*r by ring]

/-- A fixed bounded operator acting by multiplication almost everywhere.
All subsequent results are independent of the representative for the symbol. -/
structure Mult where
  op : Op H
  symbol : ℝ → ℂ
  acts : ∀ x : H, ⇑(op x) =ᵐ[volume] fun r => symbol r * x r

/-- Append a free interval or a multiplication to an already executed prefix. -/
inductive Word where
  | start
  | wait (w : Word) (t : ℝ)
  | apply (w : Word) (A : Mult)

namespace Word

/-- Reference evolution by ordinary translation on the line. -/
def original : Word → Op H
  | start => 1
  | wait w t => Shift.unitary t * original w
  | apply w A => A.op * original w

/-- Full |P| evolution, retaining the original multiplication operators. -/
def full : Word → Op H
  | start => 1
  | wait w t => flow t * full w
  | apply w A => A.op * full w

/-- Positive frequencies, compressing after each multiplication. -/
def hardy : Word → Op Hardy.Space
  | start => 1
  | wait w t => Hardy.flow t * hardy w
  | apply w A => compress Hardy.embed A.op * hardy w

def elapsed : Word → ℝ
  | start => 0
  | wait w t => elapsed w + t
  | apply w _ => elapsed w

theorem boosted (w : Word) (a : ℝ) (x : H) :
    w.original (W 0 a x) = phase (-w.elapsed*a) • W 0 a (w.original x) := by
  induction w with
  | start => simp [elapsed,original,phase_zero]
  | wait w t ih =>
    rw [original,elapsed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      unitary_apply,unitary_apply,ih,map_smul,shift_boost,smul_smul,← phase_add,neg_add,add_mul]
  | apply w A ih =>
    rw [original,elapsed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ih,map_smul,Hardy.boost_commute A.acts]

theorem norm_boosted (w : Word) (a : ℝ) (x : H) :
    ‖w.original (W 0 a x)‖ = ‖w.original x‖ := by
  rw [boosted,norm_smul,phase_norm,LinearIsometryEquiv.norm_map,one_mul]

/-- Exact leakage for the reference branch, expressed as a moving Fourier tail
of a fixed (unboosted) intermediate state. -/
def lost (w : Word) (n : ℕ) (x : H) : ℝ :=
  ‖Hardy.discarded n (fourier (w.original x))‖

theorem lost_eq (w : Word) (n : ℕ) (x : H) :
    ‖w.original (W 0 (n:ℝ) x) - project (w.original (W 0 (n:ℝ) x))‖ = w.lost n x := by
  rw [boosted,map_smul,← smul_sub,norm_smul,phase_norm,one_mul,norm_sub_rev,lost,
    ← Hardy.lift_error_eq,Hardy.lift_eq_adjoint]
  rfl

theorem lost_limit (w : Word) (x : H) : Tendsto (fun n => w.lost n x) atTop (𝓝 0) :=
  Hardy.discarded_tendsto _

#print axioms boosted
#print axioms lost_eq
#print axioms lost_limit
end Word
#print axioms one_read
#print axioms flow_gap
#print axioms shift_boost
end ADM.Slice.Fold
