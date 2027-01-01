import TorusMixData
import EinsteinCollinearCatalog

/-! # A nonvanishing TT kinetic channel for every nonparallel pair

Use the cross product w of the two real wavevectors as common normal.
The plus polarization |x|² w⊗w − (w×x)⊗(w×x) is transverse and trace-free
whenever x lies in the plane. Its normalization need not be fixed.
-/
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

def wedge (x y : Vec ℝ) : Vec ℝ :=
  ![x 1*y 2 - x 2*y 1,x 2*y 0 - x 0*y 2,x 0*y 1 - x 1*y 0]

theorem wedge_left (x y : Vec ℝ) : dot x (wedge x y) = 0 := by
  simp [dot,wedge,Fin.sum_univ_three]
  ring

theorem wedge_right (x y : Vec ℝ) : dot y (wedge x y) = 0 := by
  simp [dot,wedge,Fin.sum_univ_three]
  ring

theorem wedge_self (x : Vec ℝ) : wedge x x = 0 := by
  funext i
  fin_cases i <;> simp [wedge,mul_comm]

theorem wedge_add (x y : Vec ℝ) : wedge x (x+y) = wedge x y := by
  funext i
  fin_cases i <;> simp [wedge] <;> ring

theorem dot_wedge (w x y : Vec ℝ) :
    dot (wedge w x) (wedge w y) = dot w w * dot x y - dot w x * dot w y := by
  simp [dot,wedge,Fin.sum_univ_three]
  ring

theorem dot_positive {x : Vec ℝ} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem real_add (p q : Lattice) : direction (p+q) = direction p + direction q := by
  funext i
  simp [direction]

def polar (w x : Vec ℝ) : Tensor ℝ :=
  (dot x x) • outer w w - outer (wedge w x) (wedge w x)

theorem polar_tt {w : Vec ℝ} {p : Lattice} (h : dot w (direction p) = 0) :
    TT p (polar w (direction p)) := by
  let x := direction p
  change dot w x = 0 at h
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp only [polar,Pi.sub_apply,Pi.smul_apply,outer,smul_eq_mul,mul_comm]
  · change diag (polar w x) = 0
    simp only [polar,diag,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,outer,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change dot x x * dot w w - dot (wedge w x) (wedge w x) = 0
    rw [dot_wedge,h]
    ring
  · intro j
    change ∑ i, x i * polar w x i j = 0
    have e (i : I) : x i * polar w x i j =
        dot x x * ((x i * w i) * w j) - (x i * wedge w x i) * wedge w x j := by
      simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,outer]
      ring
    simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    change dot x x * (dot x w * w j) - dot x (wedge w x) * wedge w x j = 0
    rw [dot_comm x w,h,wedge_right]
    ring

theorem rank_trace (x y z : Vec ℝ) :
    pair (outer x x) (act (outer y y) (outer z z)) = dot x y * dot x z * dot y z := by
  have he : act (outer y y) (outer z z) = dot y z • outer y z := by
    funext i j
    simp only [act,outer,dot,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he,pair_mul,EinsteinVertex.Collinear.outer_outer]
  ring

#print axioms polar_tt
#print axioms rank_trace
theorem polar_trace {w x y z : Vec ℝ} (hx : dot w x = 0)
    (hy : dot w y = 0) (hz : dot w z = 0) :
    pair (polar w z) (act (polar w x) (polar w y)) =
      dot w w ^ 3 * (dot x x * dot y y * dot z z - dot x y * dot z x * dot z y) := by
  have he (v : Vec ℝ) : dot (wedge w v) w = 0 := by rw [dot_comm,wedge_left]
  simp only [polar,sub_act,act_sub,scale_act,act_scale,sub_pair,
    EinsteinVertex.Collinear.scale_pair,pair_sub,pair_mul,rank_trace,wedge_left,he,
    dot_wedge,hx,hy,hz,zero_mul,mul_zero,sub_zero]
  ring

/-- The contracting triad uses a common unnormalized normal. -/
theorem polar_sum (x y : Vec ℝ) :
    let w := wedge x y
    pair (polar w (x+y)) (act (polar w x) (polar w y)) =
      dot w w ^ 4 * (dot x x + dot y y + dot x y) := by
  let w := wedge x y
  have hx : dot w x = 0 := by rw [dot_comm,wedge_left]
  have hy : dot w y = 0 := by rw [dot_comm,wedge_right]
  have hz : dot w (x+y) = 0 := by rw [dot_add,hx,hy,add_zero]
  have hw : dot w w = dot x x * dot y y - dot x y * dot x y := dot_wedge x y y
  change pair (polar w (x+y)) (act (polar w x) (polar w y)) = _
  rw [polar_trace hx hy hz,dot_comm (x+y) x,dot_comm (x+y) y,
    dot_add (x+y),dot_comm (x+y) x,dot_comm (x+y) y,dot_add,dot_add,dot_comm y x]
  change dot w w ^ 3 * _ = dot w w ^ 4 * _
  rw [hw]
  ring

theorem polar_pos {x y : Vec ℝ} (hn : wedge x y ≠ 0) :
    let w := wedge x y
    0 < pair (polar w (x+y)) (act (polar w x) (polar w y)) := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn (by funext i; fin_cases i <;> simp [wedge])
  have h0 (v : Vec ℝ) : 0 ≤ dot v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp : 0 < dot x x + dot y y + dot x y := by
    have e := h0 (x+y)
    rw [dot_add,dot_comm (x+y) x,dot_comm (x+y) y,dot_add,dot_add,dot_comm y x] at e
    linarith [dot_positive hx,h0 y]
  exact lt_of_lt_of_eq (mul_pos (pow_pos (dot_positive hn) 4) hp) (polar_sum x y).symm

#print axioms polar_trace
#print axioms polar_sum
#print axioms polar_pos

end ADM.Quantum.TorusModuli.Mix
