import LatticeLiftSmooth

/-! # Every truncation realizes the prescribed smooth canonical tangent

The unshifted tangent includes the Hessian of the volume functional.
The correction polynomial is in the shifted momentum variable. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge synth Extension SmoothSlice)

theorem volume_unpacked (z : Q) : HJ.momentumAt z HJ.volume = pack (volumeCovector z 1) := by
  rw [HJ.volume,HJ.momentumAt_label]
  exact metric_volume_mom z

theorem fixture (z : Q) (c : ℝ) (P : Tensor R) (hs : Sym P) :
    pack ((initial z c P hs).P,(initial z c P hs).ρ) =
      HJ.movedMomentum c z (packT P) := by
  rw [HJ.movedMomentum,volume_unpacked]
  change pack (c • (volumeCovector z 1).1 + P,0) =
    c • pack (volumeCovector z 1) + pack (P,0)
  rw [← packLinear_apply (volumeCovector z 1),← packLinear_apply (P,0),
    ← map_smul,← map_add,packLinear_apply]
  simp only [volumeCovector,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]

theorem moved_regular {h : Tensor R} (hh : Transverse h) (c : ℝ)
    {P : ℝ → Tensor R} (hp : MatrixTaylor h P) (i : J) :
    Taylor h (fun t => HJ.movedMomentum c (path h t) (packT (P t)) i) := by
  simp only [HJ.movedMomentum,volume_unpacked,
    volumeCovector,Pi.add_apply,Pi.smul_apply,one_mul]
  cases i with
  | none =>
    change Taylor h (fun _ => c • (0:R) + 0)
    simpa only [smul_zero,add_zero] using (Taylor.fixed (h := h) Trig.zero)
  | some i =>
    exact ((((Taylor.fixed .half_const).mul .volume).mul (path_inverse hh i.1 i.2)).scale c).add
      (hp i.1 i.2)

theorem higher_zero {a : R} (ha : Trig a) (n : ℕ) :
    Variation (fun t : ℝ => t^(n+2) • a) 0 := by
  have ht := (Taylor.fixed (h := 0) ha).param_mul (n+1)
  have d := ht.variation (G := fun t => t^(n+2) • a) (by
    filter_upwards with t
    simp only [zero_pow (by omega : n+2 ≠ 0),zero_smul,zero_add,smul_smul,pow_succ' _ (n+1)])
  simpa only [zero_pow (by omega : n+1 ≠ 0),zero_smul] using d

variable {S : Finset Site} {x p : Data} {c : ℝ} {A : ℕ → Tensor R}

theorem Lift.tangent_shifted (ha : Lift S x p c A) (n : ℕ) (i : J) :
    Variation (fun t => packT (partialSum A n t) i) (synth S p i) := by
  induction n with
  | zero =>
    simp only [partial_zero,ha.tangent,map_smul,metric_pack,Pi.smul_apply]
    simpa only [zero_add] using Variation.line 0 (synth S p i)
  | succ n ih =>
    have he : Trig (packT (A (n+1)) i) := by
      cases i with
      | none => exact Trig.zero
      | some j => exact (ha.correction n).trig j.1 j.2
    simp only [partial_succ,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    simpa only [add_zero] using ih.add (higher_zero he n)

theorem smooth_config (S : Finset Site) (x : Data) (i : J) :
    SmoothSlice (fun t => (path (metricField S x) t).val i) (synth S x i) := by
  apply LatticeCharge.smooth_affine ((flat 0).val i)
  filter_upwards [move_line (flat 0) (metricField S x,0) (metric_tt S x).sym] with t ht
  rw [path,ht,Pi.add_apply,Pi.smul_apply]
  exact congrArg (fun v => (flat 0).val i + t • v) (congrFun (metric_pack S x) i)

theorem Lift.smooth_extension (ha : Lift S x p c A) (n : ℕ) :
    Extension 0 c S x p (path (metricField S x)) (fun t =>
      let W := initial (path (metricField S x) t) c (partialSum A n t) ((ha.exact_order n).sym t)
      pack (W.P,W.ρ)) := by
  have hd := ha.exact_order n
  simp only [fixture]
  constructor
  · rw [path_start,HJ.rescale_zero]; rfl
  · rw [hd.start,map_zero]
  · intro i
    rw [Real.exp_zero,one_smul]
    exact smooth_config S x i
  · intro i
    simp only [neg_zero,Real.exp_zero,one_smul]
    have hm := LatticeCharge.volume_momentum_variation
      (z := path (metricField S x)) (LatticeCharge.projected_synth S x)
      (fun j => (smooth_config S x j).jets) i
    exact ⟨(moved_regular (metric_tt S x) c hd.reg i).smooth (metric_tt S x),
      ((hm.smul c).add (ha.tangent_shifted n i)).pointwise⟩

#print axioms Lift.smooth_extension
end ADM.Quantum.LatticeLift
