import LatticeReducedEnergy

/-! # True first variations on the affine metric pencil and corrected momentum -/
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
open EinsteinKinetic (MatJet)
open EinsteinVertex (jet_sum)
open scoped ContDiff

variable {h k : Tensor R}

theorem metric_jet (hh : Transverse h) :
    MatJet (fun t => (g (path h t)).q) h := by
  intro i j
  refine (JetVariation.line (delta i j) (h i j)).congr ?_
  filter_upwards [path_q hh.sym] with t ht
  rw [ht]; rfl

theorem b_jet (hh : Sym h) :
    MatJet (fun t => (g (path h t)).b) (-h) := by
  intro i j
  simpa only [path,read_b,Dust.velocity_b,HJ.origin_inverse,project_pack (h,0) hh,
    unpack_pack,delta_both,Pi.neg_apply] using
    region.jet (flat 0) (metric.b i j) (pack (h,0))

theorem v_jet (hh : Transverse h) : JetVariation (vol h) 0 := by
  simpa only [vol,path,read_v,velocity_v,HJ.origin_inverse,project_pack (h,0) hh.sym,
    unpack_pack,delta_both,Metric.dv,flat_q,hh.trace,mul_zero] using
    region.jet (flat 0) metric.v (pack (h,0))

theorem w_jet (hh : Transverse h) : JetVariation (inv h) 0 := by
  simpa only [inv,path,read_w,velocity_w,HJ.origin_inverse,project_pack (h,0) hh.sym,
    unpack_pack,delta_both,Metric.dw,flat_q,hh.trace,mul_zero,neg_zero] using
    region.jet (flat 0) metric.w (pack (h,0))

theorem dens_jet (hh : Transverse h) :
    MatJet (fun t => (g (path h t)).dens) (-h) := by
  simpa only [Metric.dens,vol,zero_smul,zero_add,path_start,HJ.origin_volume,one_smul]
    using (b_jet hh.sym).scale (v_jet hh)

theorem pair_jet {A B : Mat} {a b : Tensor R} (ha : MatJet A a) (hb : MatJet B b) :
    JetVariation (fun t => pair (A t) (B t)) (pair a (B 0) + pair (A 0) b) := by
  simp only [pair,← Finset.sum_add_distrib]
  exact jet_sum fun i => jet_sum fun j => (ha i j).mul (hb i j)

/-- P/t has a removable singularity, with derivative exactly Z(0). -/
def normalized (δ : ℝ) (k : Tensor R) (Z : Mat) (t : ℝ) : Tensor R :=
  k + t • Z (Real.arcsin (t/δ))

theorem lifted_factor (δ : ℝ) (k : Tensor R) (Z : Mat) (t : ℝ) :
    lifted δ k Z t = t • normalized δ k Z t := by
  rw [lifted,normalized,smul_add,smul_smul,sq]

theorem normalized_zero (δ : ℝ) (k : Tensor R) (Z : Mat) :
    normalized δ k Z 0 = k := by rw [normalized,zero_smul,add_zero]

private theorem smooth_arc {u : ℝ} (hu : |u| < 1) :
    ContDiffAt ℝ ∞ Real.arcsin u := by
  obtain ⟨a,b⟩ := abs_lt.mp hu
  have hp : 0 < Real.cos (Real.arcsin u) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith)
  exact Real.sinPartialHomeomorph.contDiffAt_symm_deriv hp.ne' ⟨a,b⟩
    (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt

theorem normalized_jet {δ r : ℝ} (hd : 0 < δ) (k : Tensor R) {Z : Mat} (hm : Mcost Z r) :
    MatJet (normalized δ k Z) (Z 0) := by
  intro i j
  have h := (hm i j).smooth
  apply LatticeCharge.SmoothSlice.jets
  refine ⟨?_,?_⟩
  · have a : SmoothNear (fun t => Z (Real.arcsin (t/δ)) i j) := by
      refine ⟨δ,hd,?_⟩
      intro y hy
      have hu : |y.1 / δ| < 1 := by
        rw [abs_div,abs_of_pos hd,div_lt_one hd]; exact hy
      have e : ContDiffAt ℝ ∞ (fun z : ℝ × Point => (Real.arcsin (z.1/δ),z.2)) y :=
        ((smooth_arc hu).comp y (contDiffAt_fst.div_const δ)).prodMk contDiffAt_snd
      exact (h.contDiffAt.comp y e).contDiffWithinAt
    simpa only [normalized,Pi.add_apply,Pi.smul_apply,smul_mul_assoc,one_mul] using
      (SmoothNear.fixed (k i j)).add (SmoothNear.param.mul a)
  · intro x
    have e : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.arcsin (t/δ), x)) 0 :=
      ((smooth_arc (show |(0:ℝ)/δ| < 1 by simp)).comp 0
        (contDiffAt_id.div_const δ)).prodMk contDiffAt_const
    have d := ((h.contDiffAt.comp (0:ℝ) e).differentiableAt (by simp)).hasDerivAt
    simpa [normalized,Function.comp_def,smul_eq_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul d).const_add (eval x (k i j))

#print axioms normalized_jet
#print axioms dens_jet
end ADM.Quantum.LatticeReduced
