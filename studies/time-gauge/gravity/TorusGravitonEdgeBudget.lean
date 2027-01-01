import TorusGravitonEdgeTravel

/-! # Number of excitations, taper depth and total derivative cost -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

def cap (h : ℝ) := ⌊(h⁻¹) ^ ((1:ℝ)/128)⌋₊ - 1
def depth (N : ℕ) := (N+1)^2
def Affordable (h : ℝ) (N : ℕ) : Prop := ((N:ℝ)+1)^8 * h^((1:ℝ)/16) ≤ 1

theorem cap_limit : Tendsto cap (𝓝[>] (0:ℝ)) atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/128)).comp tendsto_inv_nhdsGT_zero))

theorem cap_budget (hh : 0 < h) (hu : h ≤ 1) : Affordable h (cap h) := by
  let r := (h⁻¹) ^ ((1:ℝ)/128)
  have hr : 1 ≤ r :=
    Real.one_le_rpow (one_le_inv₀ hh |>.mpr hu) (by norm_num)
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have he : (cap h:ℝ)+1 ≤ r := by
    rw [← Nat.cast_add_one,show cap h + 1 = ⌊r⌋₊ from Nat.sub_add_cancel hn]
    exact Nat.floor_le (zero_le_one.trans hr)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 8)
    (show 0 ≤ h^((1:ℝ)/16) by positivity)).trans_eq ?_
  unfold r
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ h⁻¹),
    show (1:ℝ)/128 * ((8:ℕ):ℝ) = 1/16 by norm_num,Real.inv_rpow hh.le,
    inv_mul_cancel₀ (by positivity)]

theorem depth_gt (N : ℕ) : N < depth N :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (le_self_pow₀ (by omega) (by decide))

theorem depth_cast (N : ℕ) : (depth N:ℝ) = ((N:ℝ)+1)^2 := by
  simp [depth]

theorem initial_cost (N : ℕ) :
    (N:ℝ)/depth N + 1/((N:ℝ)+1) + 1/depth N = 2/((N:ℝ)+1) := by
  rw [depth_cast]
  field_simp
  ring

def perEntry (C h : ℝ) (N : ℕ) :=
  C*((N:ℝ)+1) * exp 8 * ((depth N:ℝ)+1)^2 * h^((1:ℝ)/16)

theorem table_cost (hC : 0 ≤ C) (hh : 0 < h) (hb : Affordable h N) :
    depth N * perEntry C h N ≤ 4*C*exp 8 / ((N:ℝ)+1) := by
  have h1 : 1 ≤ (depth N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (depth_gt N)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (depth N:ℝ)+1)
    (by linarith only [h1] : (depth N:ℝ)+1 ≤ 2*depth N) 2
  rw [perEntry,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  rw [depth_cast]
  refine le_trans (b := 4*C*exp 8 * (((N:ℝ)+1)^8 * h^((1:ℝ)/16))) (by ring_nf; exact le_rfl) ?_
  exact mul_le_of_le_one_right (by positivity) hb

#print axioms cap_limit
#print axioms cap_budget
#print axioms depth_gt
#print axioms depth_cast
#print axioms initial_cost
#print axioms table_cost

end ADM.Quantum.Osgood.Pair.Edge
