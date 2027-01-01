import TorusStripeBlock

/-! # The exact clock lapse, mean-zero shift and initial canonical metric rate -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Helix (anisotropy constField eval_constField)
open TorusMetric (drift bend)
open LatticeGauge (strain)

def lapse (H p : ℝ) : R := constField (factor p/H)
def shift (p : ℝ) : Vec R := axial (-factor p/2) p

/-- Eigenvalues of the mixed second fundamental form, including H. -/
def expansion (H p : ℝ) : Tensor R :=
  H • block (1 + (1/2:ℝ) • wave p ^2) (1+wave p) (1-wave p)

def rate (p : ℝ) : Coord :=
  (-(factor p * mass p)/3 : ℝ) • anisotropy + (2 * factor p * p) • mode

theorem drift_trial (s H p : ℝ) :
    drift s (flat 0) (trial s H p) =
      H • ((2:ℝ) • bare p + (wave p ^ 2) • (delta : Tensor R)) := by
  rw [drift,bend,flat_weight,flat_q,one_smul,TorusMetric.normal,delta_both,
    trial_trace,trial,Real.exp_neg]
  funext i j
  apply eval_ext; intro x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_smul,
    map_mul,map_sub,map_add,map_neg]
  field_simp
  ring

theorem twice_expansion (s H p : ℝ) :
    (-(-4*H)/2:ℝ) • (delta : Tensor R) + drift s (flat 0) (trial s H p) =
      (2:ℝ) • expansion H p := by
  rw [drift_trial,block_delta,bare,expansion]
  simp only [block_scale,block_weight,block_add]
  congr 1 <;> apply eval_ext <;> intro x <;>
    simp only [map_smul,map_one,map_zero,map_mul,map_add,map_sub,map_neg,smul_eq_mul] <;> ring

theorem free_rate (p : ℝ) : LatticeAtlas.Free (frame (rate p)) := frame_free _

theorem candidate (hH : H ≠ 0) (p : ℝ) :
    lapse H p • ((2:ℝ) • expansion H p) + lie chart (shift p) delta - (2:ℝ) • delta =
      frame (rate p) := by
  rw [← show strain (shift p) = lie chart (shift p) delta from rfl,shift,axial_strain,
    rate,map_add,map_smul,map_smul,frame_axis,frame_mode]
  have hn := (denom_pos p).ne'
  rw [block_delta,expansion]
  simp only [block_scale,block_weight,block_add,block_sub]
  congr 1 <;> apply eval_ext <;> intro x <;>
    simp only [map_smul,map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_one,map_zero,
      smul_eq_mul,lapse,eval_constField,wave,cs_eval,factor] <;> field_simp [hn,hH] <;> ring

theorem shift_mean (p : ℝ) (j : I) : avg (shift p j) = 0 := axial_mean _ _ _

theorem shift_derivative (p : ℝ) :
    chart.d 0 (shift p 0) = (factor p/2:ℝ) • (constField (mass p) - wave p ^ 2) := by
  change chart.d 0 ((-factor p/2:ℝ) • offset p) = _
  rw [Derivation.map_smul,offset_d,neg_div,neg_smul,← smul_neg,neg_sub]

theorem shift_ne (hp : p ≠ 0) : shift p ≠ 0 := by
  intro he
  have h : (-factor p/2:ℝ) • offset p = 0 := congrFun he 0
  exact offset_ne hp ((smul_eq_zero.mp h).resolve_left
    (div_ne_zero (neg_ne_zero.mpr (factor_pos p).ne') two_ne_zero))

variable (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
include hd hp

theorem free_motion :
    residual u (data s H p) (lapse H p) (shift p) = frame (rate p) := by
  rw [residual,no_position hd,add_zero,core hd,momentum hd hp]
  change lapse H p • ((-(-4*H)/2:ℝ) • (delta : Tensor R) + drift s (flat 0) (trial s H p)) +
    lie chart (shift p) delta - (2:ℝ) • delta = frame (rate p)
  rw [twice_expansion,candidate (branch u)]

theorem gauge (b : Gauge u) :
    b.N (data s H p) = lapse H p ∧ b.shift (data s H p) = shift p := by
  have he := (b.mean_zero_unique hd _ _ (shift_mean p)).mp
    (show LatticeAtlas.Free (residual u (data s H p) (lapse H p) (shift p)) by
      rw [free_motion hd hp]; exact free_rate _)
  exact ⟨he.1.symm,he.2.symm⟩

theorem speed (b : Gauge u) : b.speed (data s H p) = frame (rate p) := by
  rw [Gauge.speed,(gauge hd hp b).1,(gauge hd hp b).2,free_motion hd hp]

#print axioms gauge
#print axioms speed
#print axioms shift_ne

end ADM.Quantum.TorusAtlas.Stripe
