import TorusHomogeneousKick

/-! # A scale-free shear readout of the physical metric -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open LatticeChart (shifted shifted_delta shifted_scale avg_pair_shift)
open TorusMetric
open TorusModuli (uniform basis)

/-- The constant component of the reference trace, normalized at the identity. -/
def scaleSquared (q : Tensor R) := avg (pair delta q) / 3

/-- No clock parameter, atlas coordinate, or momentum enters this formula. -/
def reading (j : Fin 5) (q : Tensor R) :=
  avg (pair (basis j) q) / scaleSquared q

theorem scale_exact (hd : Ball s u.t d) :
    scaleSquared (u.q d) = Real.exp (2*d.1) := by
  have h3 : avg (3 : R) = 3 := by
    rw [show (3:R) = (3:ℝ) • (1:R) by rw [Algebra.smul_def,map_ofNat,mul_one],
      map_smul,avg_one,smul_eq_mul,mul_one]
  rw [scaleSquared,u.decoded_metric hd,pair_rate,map_smul,pair_add,LatticeChart.delta_trace,
    (frame_free _).trace,add_zero,h3,smul_eq_mul]
  ring

theorem reading_exact (hd : Ball s u.t d) (j : Fin 5) :
    reading j (u.q d) = d.2.1.1 j := by
  rw [reading,scale_exact hd,u.q_hom hd,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem uniform_shift (v : Point) (x : Hom) : shifted v (uniform x) = uniform x := by
  funext i j
  change translate v ((TorusModuli.matrix x i j) • (1 : R)) = _
  rw [translate_smul]
  rfl

/-- The reference tensor basis is fixed, so integrated readings descend
through the residual translations even at inhomogeneous configurations. -/
theorem reading_shift (j : Fin 5) (v : Point) (q : Tensor R) :
    reading j (shifted v q) = reading j q := by
  have h₁ := avg_pair_shift v delta q
  have h₂ := avg_pair_shift v (basis j) q
  rw [shifted_delta] at h₁
  rw [basis,uniform_shift] at h₂
  rw [reading,reading,scaleSquared,scaleSquared,h₁,basis,h₂]

theorem reading_scale (j : Fin 5) (q : Tensor R) {a : ℝ} (ha : a ≠ 0) :
    reading j (a • q) = reading j q := by
  rw [reading,reading,scaleSquared,scaleSquared,pair_rate,pair_rate,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_div_assoc a _ 3,mul_div_mul_left _ _ ha]

theorem Pure.frame_shift {x : Coord} (h : x.2 = 0) (v : Point) :
    shifted v (frame x) = frame x := by
  rw [frame_apply,h,map_zero,add_zero,uniform_shift]

theorem Pure.metric_shift (hp : Pure d) (hd : Ball s u.t d) (v : Point) :
    shifted v (u.q d) = u.q d := by
  rw [u.decoded_metric hd,shifted_scale,LatticeChart.shifted_add,shifted_delta,frame_shift hp.1]

theorem Pure.momentum_shift (hp : Pure d) (hd : Ball s u.t d) (v : Point) :
    shifted v (u.P d) = u.P d := by
  have h : project ∅ d = TorusQuantum.action v (project ∅ d) := by
    have h' : ∀ x : LatticeChart.Coord ∅, x = LatticeChart.orbit v x := by
      intro x
      funext i
      exact False.elim (Finset.notMem_empty _ i.property)
    exact Prod.ext rfl (Prod.ext (Prod.ext rfl (h' _)) (Prod.ext rfl (h' _)))
  have he := Clip.shift_correction (u := u) (e := project ∅ d) (f := project ∅ d) v
    (hd.truncate ∅) (hd.truncate ∅) h
  change u.Z (cutoff ∅ d) = shifted v (u.Z (cutoff ∅ d)) at he
  rw [hp.truncate] at he
  rw [u.decoded_momentum hd,LatticeChart.shifted_add,shifted_scale,frame_shift hp.2,← he]

#print axioms reading_exact
#print axioms reading_shift
#print axioms reading_scale
#print axioms Pure.metric_shift
#print axioms Pure.momentum_shift

end ADM.Quantum.TorusAtlas.Homogeneous
