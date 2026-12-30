import LatticeChartRay

/-! # Linearized equations at any homogeneous slice -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)

open EinsteinVertex (jet_sum)
variable {A : ℝ → Tensor R} {T h : Tensor R}

theorem first_sym (hA : MatJet A T) (hs : ∀ t, Sym (A t)) : Sym T := by
  intro i j
  apply eval_ext
  intro y
  exact ((hA i j).base.pointwise y).unique (((hA j i).base.pointwise y).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (eval y) (hs t i j)))

theorem first_scalar (hh : Transverse h) (hA : MatJet A T) (h0 : A 0 = 0) (b : ℝ) :
    JetVariation (fun t => scalarEq (path h t) b (A t)) (pair delta T) := by
  let Q := fun t => (g (path h t)).q
  have hq : MatJet Q h := metric_jet hh
  have hQ : Q 0 = delta := by rw [show Q 0 = (g (path h 0)).q from rfl,path_start,flat_q]
  have ht : JetVariation (fun t => pair (Q t) (A t)) (pair delta T) := by
    simpa only [h0,pair_zero,hQ,zero_add] using pair_jet hq hA
  have hs : JetVariation (fun t => (g (path h t)).ric) 0 := by
    simpa only [path,scalar_read,scalar_linear hh] using
      region.jet (flat 0) metric.ric (pack (h,0))
  have v (t : ℝ) : both (Q t) (A t) = act (Q t) (act (A t) (Q t)) := by
    rw [both_act,sym_transpose (g _).sq]
  have hp : JetVariation (fun t => pair (A t) (both (Q t) (A t))) 0 := by
    simp only [v]
    have hL := pair_jet hA (hq.mul (hA.mul hq))
    rw [h0,hQ,delta_act,act_delta,pair_zero,zero_pair,add_zero] at hL
    exact hL
  have hK := (w_jet hh).mul (hp.sub ((JetVariation.const (half R)).mul (ht.mul ht)))
  have hg := ht.sub ((hK.sub ((v_jet hh).mul hs)).smul b)
  simp only [h0,pair_zero,zero_mul,mul_zero,add_zero,sub_zero,smul_zero] at hg
  exact hg

theorem first_flux (hh : Transverse h) (hA : MatJet A T) (h0 : A 0 = 0) (j : I) :
    JetVariation (fun t => LatticeLift.flux (g (path h t)).q (A t) j)
      (LatticeLift.flux delta T j) := by
  have hq := metric_jet hh
  unfold LatticeLift.flux
  refine jet_sum fun i => jet_sum fun l => ?_
  have e := ((hA i l).mul ((hq i l).d j)).sub
    ((((hA i l).mul (hq j l)).d i).add (((hA i l).mul (hq i j)).d l))
  simpa only [h0,Pi.zero_apply,zero_mul,add_zero,path_start,flat_q] using e

theorem first_trace (hh : Transverse h) (hA : MatJet A T) (h0 : A 0 = 0) (b : ℝ)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), scalarEq (path h t) b (A t) = 0) : pair delta T = 0 := by
  apply eval_ext
  intro y
  exact ((first_scalar hh hA h0 b).base.pointwise y).unique
    ((JetVariation.const 0).base.pointwise y |>.congr_of_eventuallyEq
      (he.mono fun _ ht => congrArg (eval y) ht))

theorem first_div (hh : Transverse h) (hA : MatJet A T) (h0 : A 0 = 0) (ht : Sym T)
    (m : I → ℝ) (he : ∀ j : I, ∀ᶠ t in 𝓝 (0:ℝ),
      LatticeLift.flux (g (path h t)).q (A t) j = (t^2 * m j) • (1:R)) :
    divT chart T = 0 := by
  funext j
  apply eval_ext
  intro y
  have hu : HasDerivAt (fun t : ℝ => t^2*m j) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (m j)
  have hv := ((first_flux hh hA h0 j).base.pointwise y).unique
    (hu.congr_of_eventuallyEq (by
      filter_upwards [he j] with t he'
      rw [he',map_smul,map_one,smul_eq_mul,mul_one]))
  rw [flux_flat ht,map_neg,map_add] at hv
  rw [Pi.zero_apply,map_zero]
  linarith

#print axioms first_trace
#print axioms first_div
end ADM.Quantum.LatticeChart
