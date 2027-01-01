import LatticeAtlasBridge
import LatticeAtlasUniform

/-! # Uniform convergence of the *physical* metric, canonical momentum and correction -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

variable (v : Soft s c) (u : Atlas s c)
theorem Soft.cofactor (i j : I) :
    Cost (fun y => cof (g (rawQ v.h v.t y)).q i j) 8 := by
  have h := v.bounds.q
  have e (a b c d e f k l : I) : Cost (fun y =>
      (g (rawQ v.h v.t y)).q a b * (g (rawQ v.h v.t y)).q c d -
      (g (rawQ v.h v.t y)).q e f * (g (rawQ v.h v.t y)).q k l) 8 :=
    (((h a b).mul (h c d)).sub ((h e f).mul (h k l))).mono (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact e _ _ _ _ _ _ _ _

theorem Soft.covector (i j : I) :
    Cost (fun y => (volumeCovector (rawQ v.h v.t y) 1).1 i j) 8 := by
  simp only [covector_cof]
  exact (((Cost.real (1/2)).mul v.bounds.inv).mul (v.cofactor i j)).mono (by norm_num)


theorem Soft.metric_cost (r : ℝ) : Mcost (v.metric r) (|Real.exp (2*r)| * 2) := by
  intro i j
  exact (v.bounds.q i j).scale _

theorem Soft.momentum_cost (r : ℝ) (i j : I) :
    ∃ m, Cost (fun w => v.momentum r w i j) m :=
  ⟨_,(((v.covector i j).scale (Real.exp r)).scale c).add
    ((v.bounds.data i j).add (v.regular.cost i j))⟩

theorem Soft.energy_continuous (r : ℝ) : Continuous (v.energy r) := by
  have h := ((v.bounds.data.add v.regular.cost).pair (v.metric_cost r)).smooth_mean.continuous
  exact continuous_const.mul (continuous_const.mul h)

theorem Soft.Z_limit (e : u.t ≤ v.t) (h : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => u.Z (cutoff S d) i j) (u.Z d i j) := by
  have hz := smooth_limit (v.regular.cost i j) (v.tag_limit u e h)
  simpa only [v.correction u e h,show ∀ S, v.Y (v.tag (cutoff S d)) = u.Z (cutoff S d)
    from fun S => v.correction u e (h.cutoff S)] using hz

theorem Soft.q_limit (e : u.t ≤ v.t) (h : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => u.q (cutoff S d) i j) (u.q d i j) := by
  have hz := smooth_limit (v.metric_cost d.1 i j) (v.tag_limit u e h)
  simpa only [v.metric_eq u e h,show ∀ S, v.metric d.1 (v.tag (cutoff S d)) =
    u.q (cutoff S d) from fun S => v.metric_eq u e (h.cutoff S)] using hz

theorem Soft.W_limit (e : u.t ≤ v.t) (h : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => (u.W (cutoff S d)).P i j) ((u.W d).P i j) := by
  obtain ⟨_,hm⟩ := v.momentum_cost d.1 i j
  have hs (S : Finset Site) :
      (u.W (cutoff S d)).P = v.momentum d.1 (v.tag (cutoff S d)) := by
    rw [← v.momentum_eq u e (h.cutoff S)]
    rfl
  simp only [hs,← v.momentum_eq u e h]
  exact smooth_limit hm (v.tag_limit u e h)

theorem Soft.H_limit (e : u.t ≤ v.t) (h : Ball s u.t d) :
    Tendsto (fun S => u.H (cutoff S d)) atTop (𝓝 (u.H d)) := by
  have hz := ((v.energy_continuous d.1).tendsto (v.tag d)).comp (v.tag_limit u e h)
  simpa only [Function.comp_def,v.energy_eq u e h,
    show ∀ S, v.energy d.1 (v.tag (cutoff S d)) = u.H (cutoff S d)
    from fun S => v.energy_eq u e (h.cutoff S)] using hz

#print axioms Soft.q_limit
#print axioms Soft.W_limit
#print axioms Soft.H_limit
end ADM.Quantum.LatticeAtlas
