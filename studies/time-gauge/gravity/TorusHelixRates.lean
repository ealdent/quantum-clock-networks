import TorusHelixForce

/-! # The two-dimensional projection in each canonical variable is exact -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open LatticeLift (pair_rate)
open Homogeneous (Rate)

theorem mean_const (r : ℝ) : avg (constField r) = r := by
  have he : constField r = r • (1:R) := by apply eval_ext; simp
  rw [he,map_smul,avg_one,smul_eq_mul,mul_one]

/-- Dual coordinates. The norms squared of the two directions are 6 and 2. -/
def compress (D : Coord → ℝ) : Plane := (D anisotropy / 6,D oscillation / 2)

theorem recover (ha : Shape A) {D : Coord → ℝ} (h : ∀ p, avg (pair (frame p) A) = D p) :
    Project.Matches D (frame (put (compress D))) := by
  obtain ⟨k,r,z,rfl⟩ := ha
  have he : compress D = ((r-k)/3,z) := by
    rw [compress,← h _,← h _,frame_anisotropy,frame_oscillation,screw_pair,screw_pair,
      mean_const,mean_const]
    congr 1 <;> ring
  have hq : frame (put (compress D)) + ((k+2*r)/3) • (delta : Tensor R) = screw k r z := by
    rw [he,frame_put,← screw_delta,screw_scale,screw_add]
    congr 1 <;> dsimp <;> ring
  apply Project.matches_of_all
  intro p
  rw [← h,← hq,pair_add,pair_rate,pair_comm _ delta,(frame_free p).trace,smul_zero,add_zero]

def rhs (u : Atlas s c) (y : Params) : Params :=
  (1,compress (u.velocity (lift y)),compress (u.force (lift y)))

theorem Prepared.rate {y : Params} (h : Prepared u y) :
    Rate u (lift y) (lift (rhs u y)) := by
  obtain ⟨b⟩ := gauge_exists u
  refine ⟨rfl,recover (h.speed b) (b.velocity h.ball),recover (h.canonical b) ?_⟩
  intro p
  rw [pair_comm]
  exact b.force_pair h.ball p

theorem rhs_smooth {y : Params} (hd : Ball s u.t (lift y)) : ContDiffAt ℝ ∞ (rhs u) y := by
  have he : ContDiffAt ℝ ∞ (fun d => fderiv ℝ u.H (lift d)) y :=
    (u.analytic_H hd).fderiv.contDiffAt.comp y lift.contDiff.contDiffAt
  have hx (p : Coord) : ContDiffAt ℝ ∞ (fun d => u.velocity (lift d) p) y :=
    contDiffAt_const.mul (he.clm_apply contDiffAt_const)
  have hp (x : Coord) : ContDiffAt ℝ ∞ (fun d => u.force (lift d) x) y :=
    contDiffAt_const.mul (he.clm_apply contDiffAt_const)
  exact contDiffAt_const.prodMk
    ((((hx _).div_const 6).prodMk ((hx _).div_const 2)).prodMk
      (((hp _).div_const 6).prodMk ((hp _).div_const 2)))

#print axioms recover
#print axioms Prepared.rate
#print axioms rhs_smooth

end ADM.Quantum.TorusAtlas.Helix
