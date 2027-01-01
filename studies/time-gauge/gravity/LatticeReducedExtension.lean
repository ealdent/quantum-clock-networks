import LatticeReducedScale

/-! # Preservation of the full canonical tangent under constant rescaling -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ (rescale background movedMomentum movedTangent)
open LatticeCharge (SmoothSlice Extension)

def pencil (s : ℝ) (h : Tensor R) (t : ℝ) : Q := rescale (2*s) (path h t)

def dual (s : ℝ) (k : Tensor R) : Tensor R := Real.exp (-(2*s)) • k

theorem charge_scale (S : Finset Site) (x p : Data) (a : ℝ) :
    charge S x (a • p) = a • charge S x p := by
  funext i
  simp only [charge,LatticeCharge.angular,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem synth_scale (S : Finset Site) (p : Data) (a : ℝ) :
    synth S (a • p) = a • synth S p := by
  simp only [synth,LatticeCharge.sectionField,Pi.smul_apply,Finset.smul_sum,
    smul_add,smul_smul,smul_eq_mul]

theorem metric_scale (S : Finset Site) (p : Data) (s : ℝ) :
    metricField S (Real.exp (-(2*s)) • p) = dual s (metricField S p) := by
  rw [dual,metricField,metricField,synth_scale]
  rfl

theorem pencil_smooth (s : ℝ) (S : Finset Site) (x : Data) (i : J) :
    SmoothSlice (fun t => (pencil s (metricField S x) t).val i)
      ((Real.exp (2*s) • synth S x) i) := by
  apply LatticeCharge.smooth_affine ((rescale (2*s) background).val i)
  filter_upwards [move_line (flat 0) (metricField S x,0) (metric_tt S x).sym] with t ht
  rw [← metric_pack S x,pencil,HJ.rescale_val,HJ.rescale_val,path,ht,map_add,map_smul]
  rcases i with _ | ⟨a,b⟩
  · change (0:R) + t • 0 = 0 + t • Real.exp (2*s) • (0:R)
    simp only [smul_zero]
  · rfl

theorem scale_moved (s c : ℝ) (z : Q) (P : Fields J) :
    movedMomentum c (rescale (2*s) z) P = movedMomentum (Real.exp s*c) z P := by
  have hv : HJ.momentumAt (rescale (2*s) z) HJ.volume =
      Real.exp s • HJ.momentumAt z HJ.volume := by
    rw [volume_unpacked,volume_unpacked]
    funext i
    rcases i with _ | ⟨a,b⟩
    · exact (smul_zero (Real.exp s) : Real.exp s • (0:R) = 0).symm
    · exact congrFun (congrFun (scale_volume_gradient s z) a) b
  rw [movedMomentum,movedMomentum,hv,smul_smul,mul_comm c]

theorem pencil_extension (s c : ℝ) (S : Finset Site) (x p : Data)
    {δ r : ℝ} (hd : 0 < δ) {Z : Mat} (hr : Regular Z r) :
    Extension (2*s) c S x p (pencil s (metricField S x)) (fun t =>
      movedMomentum c (pencil s (metricField S x) t)
        (packT (lifted δ (dual s (metricField S p)) Z t))) := by
  refine ⟨by rw [pencil,path_start]; rfl,?_,pencil_smooth s S x,fun i => ?_⟩
  · simp only [lifted,zero_smul,show (0:ℝ)^2 = 0 by norm_num,zero_add,map_zero]
  have e (b : ℝ) := (lift_smooth S x (Real.exp (-(2*s)) • p) b hd hr.cost).momentum i
  simp only [metric_scale,synth_scale,neg_zero,Real.exp_zero,one_smul] at e
  constructor
  · simp only [pencil,scale_moved]
    exact (e (Real.exp s*c)).1
  · have u := (e 0).jets.base
    simp only [movedMomentum,movedTangent,zero_smul,zero_add] at u
    have hm := LatticeCharge.volume_momentum_variation
      (z := pencil s (metricField S x))
      (show project region.flip (Real.exp (2*s) • synth S x) = _ by
        rw [map_smul,LatticeCharge.projected_synth])
      (fun j => (pencil_smooth s S x j).jets) i
    exact ((hm.smul c).add u).pointwise

#print axioms pencil_extension
end ADM.Quantum.LatticeReduced
