import LatticeAtlasCharge
import LatticeCompatibility

/-! # Compatibility with the finite active charts and uniqueness across radii -/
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

variable {S : Finset Site}

theorem Expansion.finite {x : Coord S} {A : Tensor R}
    (h : Expansion (extend x) A) : A = field x := by
  funext a b
  apply eval_ext
  intro y
  have r := group_sites (h.point a b y)
  have f (i : Site) (hi : i ∉ S) :
      eval y (extend x (idx i 0) • atomTT (idx i 0) a b) +
        eval y (extend x (idx i 1) • atomTT (idx i 1) a b) = 0 := by
    simp [extend,idx,hi]
  have e : HasSum (fun i => eval y (extend x (idx i 0) • atomTT (idx i 0) a b) +
      eval y (extend x (idx i 1) • atomTT (idx i 1) a b))
      (∑ i ∈ S, (eval y (extend x (idx i 0) • atomTT (idx i 0) a b) +
        eval y (extend x (idx i 1) • atomTT (idx i 1) a b))) :=
    hasSum_sum_of_ne_finset_zero f
  refine (r.unique e).trans ?_
  change _ = eval y ((synth S (extend x)) (some (a,b)))
  simp only [synth,LatticeCharge.sectionField,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    map_sum,map_add]
  rfl

variable (u : Atlas s c) (w : Atlas t c) (v : LatticeChart.Chart S t c)
  {e : Input S}

theorem Atlas.agree (hu : Ball s u.t d) (hw : Ball t w.t d) :
    u.X d = w.X d ∧ u.K d = w.K d ∧ u.Z d = w.Z d ∧ u.H d = w.H d := by
  have hx := (u.expansionX hu).unique (w.expansionX hw)
  have hp := (u.expansionK hu).unique (w.expansionK hw)
  have hq : u.core d = w.core d := by
    apply Subtype.ext
    rw [← data_eq (u.core d),← data_eq (w.core d),u.phi,w.phi,u.metric,w.metric,hx]
  have hz : u.Z d = w.Z d := by
    refine u.bounds.compare w.bounds u.regular w.regular u.solves w.solves
      (s := param s u.t d) (t := param t w.t d) hq ?_ ?_
    · rw [hu.amount,hw.amount]
    · rw [hu.momentum,hw.momentum]
      exact congrArg (Real.exp (-(2*d.1)) • ·) hp
  exact ⟨hx,hp,hz,by rw [Atlas.H,Atlas.H,hx,hp,hz]⟩

theorem Atlas.finite (hu : Ball s u.t d) (hv : Inside t v.t e) (hr : d.1 = e.1)
    (hx : coefficient d.2.1 = extend e.2.1) (hp : coefficient d.2.2 = extend e.2.2) :
    u.z d = v.z e ∧ u.P d = v.P e ∧ u.Z d = v.Z e ∧ u.H d = v.H e ∧
      u.charge d = moment e := by
  have ex : u.X d = field e.2.1 := Expansion.finite (hx ▸ u.expansionX hu)
  have ep : u.K d = field e.2.2 := Expansion.finite (hp ▸ u.expansionK hu)
  have hq : u.core d = v.core e := by
    apply Subtype.ext
    rw [← data_eq (u.core d),← data_eq (v.core e),u.phi,v.phi,u.metric,v.metric hv,ex]
  have hz : u.Z d = v.Z e := by
    refine u.bounds.compare (Patch.of_window v.bounds) u.regular v.regular u.solves v.solves
      (s := param s u.t d) (t := bind t v.t e) hq ?_ ?_
    · rw [hu.amount,boxD,hv.amount,hr]
    · rw [hu.momentum,boxP,hv.prepare,hr]
      exact congrArg (Real.exp (-(2*e.1)) • ·) ep
  refine ⟨by rw [Atlas.z,LatticeChart.Chart.z,hq,hr],
    by rw [Atlas.P,LatticeChart.Chart.P,hz,ep,hr],hz,?_,?_⟩
  · rw [Atlas.H,LatticeChart.Chart.H,ham,ep,ex,hz,hr]
    exact congrArg (fun a => c/2 * (a + Real.exp (2*e.1) * avg (diag (v.Z e))))
      (coordinate_pair _ _ _)
  · funext j
    rw [Atlas.charge,ex,ep]
    exact charge_mean _ _ _ _

#print axioms Atlas.agree
#print axioms Atlas.finite
end ADM.Quantum.LatticeAtlas
