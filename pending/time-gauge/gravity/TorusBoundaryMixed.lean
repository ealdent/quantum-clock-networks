import TorusBoundaryCross

/-! # At least one ordering of the three directions has nonzero third derivative -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites rayCosine)
variable {n : ℕ} (hn : 0 < n) (hS : waveSites n hn ⊆ S)

theorem fromP_add (x y : TorusModuli.Coord S) :
    fromP (x+y) = fromP x + fromP y := by
  simp only [fromP,← map_add,Prod.mk_add_mk,zero_add]

theorem nonzero_cross {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (p q k : E)
    (hx : D p p k = 0) (hy : D q q k = 0)
    (hxy : D (p+q) (p+q) k ≠ 0) : D p q k ≠ 0 ∨ D q p k ≠ 0 := by
  by_contra! h
  apply hxy
  simp only [map_add,ContinuousLinearMap.add_apply,hx,hy,h.1,h.2,add_zero]

theorem distinct_cross (u : Atlas s c) :
    let D := third u.hw (s,0,0)
    let p := fromP (source₁ hn hS)
    let q := fromP (source₂ hn hS)
    let k := fromQ (sensor hn hS)
    D p q k ≠ 0 ∨ D q p k ≠ 0 := by
  intro D p q k
  have hx := evaluate hn hS u 1 0
  have hy := evaluate hn hS u 0 1
  have hxy := evaluate hn hS u 1 1
  simp only [one_smul,zero_smul,add_zero,zero_add,mul_zero,zero_mul,neg_zero,one_mul] at hx hy hxy
  apply nonzero_cross D p q k hx hy
  rw [fromP_add] at hxy
  exact hxy.trans_ne (mul_ne_zero two_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr one_ne_zero)))

#print axioms distinct_cross

end ADM.Quantum.TorusAtlas.Clip.Boundary
