import LatticeLiftCriterion
import LatticeChargeAffine

/-! # Joint smoothness near the central slice

In particular the regular remainders control any fixed number of
spatial derivatives. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open scoped ContDiff
open ShapeTime (joint)

def SmoothNear (F : ℝ → R) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ ∞ (joint F) {y : ℝ × Point | |y.1| < δ}

variable {F G : ℝ → R} {h : Tensor R}

theorem SmoothNear.fixed (a : R) : SmoothNear (fun _ => a) :=
  ⟨1,one_pos,((smooth a).comp contDiff_snd).contDiffOn⟩

theorem SmoothNear.param : SmoothNear (fun t => t • (1:R)) := by
  refine ⟨1,one_pos,?_⟩
  unfold ShapeTime.joint
  simp only [map_smul,smul_eq_mul,map_one,mul_one]
  exact contDiff_fst.contDiffOn

theorem SmoothNear.congr (hf : SmoothNear F) (e : F =ᶠ[𝓝 0] G) : SmoothNear G := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨b,hb,he⟩ := Metric.eventually_nhds_iff.mp e
  have sub : {y : ℝ × Point | |y.1| < min d b} ⊆ {y | |y.1| < d} :=
    fun _ hy => lt_of_lt_of_le hy (min_le_left d b)
  refine ⟨min d b,lt_min hd hb,(hf.mono sub).congr ?_⟩
  intro y hy
  have h0 : dist y.1 0 < b := by rw [Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hy (min_le_right d b)
  exact congrArg (eval y.2) (he h0).symm

theorem SmoothNear.common (hf : SmoothNear F) (hg : SmoothNear G) :
    ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ ∞ (joint F) {y : ℝ × Point | |y.1| < δ} ∧
      ContDiffOn ℝ ∞ (joint G) {y : ℝ × Point | |y.1| < δ} := by
  obtain ⟨d,hd,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨min d b,lt_min hd hb,hf.mono (fun _ hy => lt_of_lt_of_le hy (min_le_left d b)),
    hg.mono (fun _ hy => lt_of_lt_of_le hy (min_le_right d b))⟩

theorem SmoothNear.add (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun t => F t + G t) := by
  obtain ⟨d,hd,hf,hg⟩ := hf.common hg
  refine ⟨d,hd,?_⟩
  simpa only [joint,map_add] using hf.add hg

theorem SmoothNear.sub (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun t => F t - G t) := by
  obtain ⟨d,hd,hf,hg⟩ := hf.common hg
  refine ⟨d,hd,?_⟩
  simpa only [joint,map_sub] using hf.sub hg

theorem SmoothNear.mul (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun t => F t * G t) := by
  obtain ⟨d,hd,hf,hg⟩ := hf.common hg
  refine ⟨d,hd,?_⟩
  simpa only [joint,map_mul] using hf.mul hg

theorem smooth_volume (hh : Transverse h) : SmoothNear (vol h) := by
  have E (i j : I) : SmoothNear (fun t => (g (path h t)).q i j) := by
    refine ((SmoothNear.fixed (delta i j)).add
      (SmoothNear.param.mul (.fixed (h i j)))).congr ?_
    filter_upwards [path_q hh.sym] with t ht
    simp only [ht,Pi.add_apply,Pi.smul_apply,smul_mul_assoc,one_mul]
  have D : SmoothNear (fun t => det (g (path h t)).q) :=
    (((E 0 0).mul (((E 1 1).mul (E 2 2)).sub ((E 1 2).mul (E 2 1)))).sub
      ((E 0 1).mul (((E 1 0).mul (E 2 2)).sub ((E 1 2).mul (E 2 0))))).add
      ((E 0 2).mul (((E 1 0).mul (E 2 1)).sub ((E 1 1).mul (E 2 0))))
  obtain ⟨d,hd,he⟩ := D
  refine ⟨d,hd,he.sqrt ?_⟩
  intro y _
  exact ((admissible (path h y.1)).2.2.2 y.2).ne'

theorem Taylor.smooth (hf : Taylor h F) (hh : Transverse h) : SmoothNear F := by
  induction hf with
  | fixed _ => exact .fixed _
  | param => exact .param
  | volume => exact smooth_volume hh
  | inverse =>
    obtain ⟨d,hd,he⟩ := smooth_volume hh
    exact ⟨d,hd,he.inv (fun y _ => (vol_pos h y.1 y.2).ne')⟩
  | auxiliary =>
    obtain ⟨d,hd,he⟩ := (SmoothNear.fixed 1).add (smooth_volume hh)
    refine ⟨d,hd,he.inv ?_⟩
    intro y _
    simp only [ShapeTime.joint,map_add,map_one]
    exact (add_pos one_pos (vol_pos h y.1 y.2)).ne'
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | congr _ he hi => exact hi.congr he

#print axioms Taylor.smooth
end ADM.Quantum.LatticeLift
