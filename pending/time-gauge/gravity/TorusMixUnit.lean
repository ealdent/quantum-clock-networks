import TorusMixChannel

/-! # Torus-unit normalization and angle dependence of the mixed amplitude -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

open TensorForm (Ray forward_ne)
open EinsteinVertex.Collinear (direction forward_sum)
open LatticeTT (Lattice)

variable {S T : Finset Site} {p q : Ray} {s r c : ℝ}
open EinsteinVertex.Collinear (scale_pair outer_outer)

theorem polar_norm {w x : Vec ℝ} (hx : dot w x = 0) :
    pair (polar w x) (polar w x) = 2 * (dot w w * dot x x)^2 := by
  have he : dot (wedge w x) w = 0 := by rw [dot_comm,wedge_left]
  simp only [polar,sub_pair,pair_sub,scale_pair,pair_mul,outer_outer,wedge_left,he,
    dot_wedge,hx]
  ring

def sizeSq (k : Ray) : ℝ := dot (direction k.val) (direction k.val)
def areaSq (p q : Ray) : ℝ := dot (normal p q) (normal p q)
def mixed (p q : Ray) : ℝ := dot (direction p.val) (direction q.val)

theorem size_pos (k : Ray) : 0 < sizeSq k := direction_pos k

theorem area_pos (hi : Independent p q) : 0 < areaSq p q := dot_positive hi

theorem area_eq (p q : Ray) : areaSq p q = sizeSq p * sizeSq q - (mixed p q)^2 := by
  rw [sq]
  exact dot_wedge _ _ _

theorem size_sum (p q : Ray) :
    sizeSq (together p q) = sizeSq p + sizeSq q + 2 * mixed p q := by
  unfold sizeSq mixed
  rw [sum_direction,dot_add,dot_comm (_ + _) (direction p.val),dot_comm (_ + _) (direction q.val),
    dot_add,dot_add,dot_comm (direction q.val) (direction p.val)]
  ring

def chosen (p q k : Ray) : Tensor ℝ :=
  (areaSq p q * sizeSq k)⁻¹ • polar (normal p q) (direction k.val)

theorem chosen_tt {k : Ray} (hk : dot (normal p q) (direction k.val) = 0) :
    TT k.val (chosen p q k) := (polar_tt hk).scale _

theorem chosen_norm (hi : Independent p q) {k : Ray}
    (hk : dot (normal p q) (direction k.val) = 0) :
    pair (chosen p q k) (chosen p q k) = 2 := by
  have hn := mul_pos (area_pos hi) (size_pos k)
  rw [chosen,scale_pair,pair_mul,polar_norm hk]
  change (areaSq p q * sizeSq k)⁻¹ * ((areaSq p q * sizeSq k)⁻¹ *
      (2 * (areaSq p q * sizeSq k)^2)) = 2
  field_simp
  exact div_self hn.ne'

def strength (p q : Ray) : ℝ :=
  areaSq p q * (sizeSq p + sizeSq q + mixed p q) /
    (sizeSq (together p q) * sizeSq p * sizeSq q)

theorem strength_eq (hi : Independent p q) :
    pair (chosen p q (together p q)) (act (chosen p q p) (chosen p q q)) = strength p q := by
  have hp := size_pos p
  have hq := size_pos q
  have hr := size_pos (together p q)
  have hn := area_pos hi
  unfold chosen
  rw [scale_pair,scale_act,act_scale,pair_mul,pair_mul,sum_direction]
  have he : pair (polar (normal p q) (direction p.val + direction q.val))
      (act (polar (normal p q) (direction p.val)) (polar (normal p q) (direction q.val))) =
      areaSq p q ^ 4 * (sizeSq p + sizeSq q + mixed p q) := polar_sum _ _
  rw [he,strength]
  field_simp

theorem strength_pos (hi : Independent p q) : 0 < strength p q := by
  have hp := size_pos p
  have hq := size_pos q
  have hr := size_pos (together p q)
  have hs : 0 < sizeSq p + sizeSq q + mixed p q := by linarith [size_sum p q]
  exact div_pos (mul_pos (area_pos hi) hs) (mul_pos (mul_pos hr hp) hq)

/-- At right angles the mixed amplitude is exactly one regardless of
the frequency ratio. -/
theorem strength_perpendicular (h : mixed p q = 0) : strength p q = 1 := by
  have hp := size_pos p
  have hq := size_pos q
  rw [strength,area_eq,size_sum,h]
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,add_zero]
  field_simp

#print axioms chosen_norm
#print axioms strength_eq
#print axioms strength_pos
#print axioms strength_perpendicular
end ADM.Quantum.TorusModuli.Mix
