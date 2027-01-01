import TorusForce

/-!
# Genuine derivatives along unrestricted periodic paths

A metric jet and a shifted momentum jet suffice. Volume, reciprocal volume,
physical momentum, connection and curvature are differentiated internally.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter LatticeLift
open LatticeShear (generator)
open EinsteinKinetic (MatJet)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

namespace Force

/-- Joint smoothness along the central slice turns pointwise time
derivatives into simultaneous derivatives of all spatial jets. -/
theorem matJet_of_smooth {P : ℝ → Tensor R} {T : Tensor R}
    (hs : ∀ i j x, ContDiffAt ℝ ∞
      (fun y : ℝ × Point => eval y.2 (P y.1 i j)) (0,x))
    (hd : ∀ i j x, HasDerivAt (fun t => eval x (P t i j)) (eval x (T i j)) 0) :
    MatJet P T := by
  intro i j
  have h := variation_of_contDiffAt (F := fun t => P t i j) (f := T i j)
    (fun x => (hs i j x).of_le (by simp)) (hd i j)
  exact h.jet_of_contDiffAt (hs i j)

theorem sym_jet {P : ℝ → Tensor R} {T : Tensor R}
    (hs : ∀ t, Sym (P t)) (h : MatJet P T) : Sym T := by
  intro i j
  apply eval_ext
  intro x
  apply ((h i j).base.pointwise x).unique
  apply ((h j i).base.pointwise x).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg (eval x) (hs t i j)

/-- Normalize the unused scalar coordinate along the path to its initial
value. Neither the metric nor the vacuum generator sees this replacement. -/
def fixedScalar (u : ℝ → Q) (t : ℝ) : Q :=
  config (g (u t)).q (phi (u 0)) (admissible (u t))

theorem fixedScalar_zero (u : ℝ → Q) : fixedScalar u 0 = u 0 :=
  Subtype.ext (data_eq (u 0))

theorem local_jet {u : ℝ → Q} {A : Tensor R}
    (hq : MatJet (fun t => (g (u t)).q) A) (a : L) :
    JetVariation (fun t => region.read (fixedScalar u t) a)
      (region.velocity (u 0) a (pack (A,0))) := by
  have ha := sym_jet (fun t => (g (u t)).sq) hq
  have hj (k : J) : JetVariation (fun t => (fixedScalar u t).val k) (pack (A,0) k) := by
    rcases k with _ | ⟨i,j⟩
    · exact JetVariation.const _
    · exact hq i j
  have e := Density.variation (F := fun t => (fixedScalar u t).val) hj
    (fun t => region.valid_expr a (fixedScalar u t))
  simp only [fixedScalar_zero,region.expr_eval] at e
  rwa [Region.velocity,LinearMap.comp_apply,project_pack (A,0) ha,Density.tangent_eq]

theorem inverse_jet {u : ℝ → Q} {A : Tensor R}
    (hq : MatJet (fun t => (g (u t)).q) A) :
    JetVariation (fun t => (g (u t)).w)
      (region.velocity (u 0) metric.w (pack (A,0))) := by
  have h := local_jet hq metric.w
  simp only [read_w] at h
  exact h

theorem physical_jet (c : ℝ) {u : ℝ → Q} {P : ℝ → Tensor R} (hs : ∀ t, Sym (P t))
    {A T : Tensor R} (hq : MatJet (fun t => (g (u t)).q) A) (hp : MatJet P T) :
    ∃ W, MatJet (fun t => (initial (u t) c (P t) (hs t)).P) W := by
  refine ⟨(fun i j => c • region.velocity (u 0) (region.momenta metric.v (some (i,j)))
      (pack (A,0))) + T,fun i j => ?_⟩
  have e (t : ℝ) : region.read (fixedScalar u t) (region.momenta metric.v (some (i,j))) =
      (volumeCovector (u t) 1).1 i j :=
    congrFun (metric_volume_mom (fixedScalar u t)) (some (i,j))
  have h := ((local_jet hq (region.momenta metric.v (some (i,j)))).smul c).add (hp i j)
  simp only [e] at h
  exact h

theorem fixed_derivative (c : ℝ) (u : ℝ → Q) (P : Tensor R) (hp : Sym P)
    {A : Tensor R} (N : R) (X : Vec R) (hq : MatJet (fun t => (g (u t)).q) A) :
    HasDerivAt (fun t => generator c N X P hp (u t))
      (-avg (pair (momentumRate c (u 0) P hp N X) A)) 0 := by
  have h := (local_jet hq (density c P hp N X)).base.average
  simp_rw [value] at h
  rw [momentumRate_pair,neg_neg]
  exact h

end Force

/-- The two terms in the full differential are computed separately, with
the momentum variation taken in the shifted canonical coordinate. -/
theorem generator_hasDerivAt (c : ℝ) (z : ℝ → Q) (P : ℝ → Tensor R)
    (hs : ∀ t, Sym (P t)) {A T : Tensor R} (N : R) (X : Vec R)
    (hq : MatJet (fun t => (g (z t)).q) A) (hP : MatJet P T) :
    HasDerivAt (fun t => generator c N X (P t) (hs t) (z t))
      (avg (pair T (motion (z 0) N X (initial (z 0) c (P 0) (hs 0)).P)) -
        avg (pair (momentumRate c (z 0) (P 0) (hs 0) N X) A)) 0 := by
  obtain ⟨W,hW⟩ := Force.physical_jet c hs hq hP
  have hd := delta_generator c z P hs N X hq (Force.inverse_jet hq) hP hW
  have hf := Force.fixed_derivative c z (P 0) (hs 0) N X hq
  simpa only [sub_add_cancel,← sub_eq_add_neg] using hd.fun_add hf

/-- Actual vacuum solutions of all constraints give zero differential
along the path, with no momentum evolution law assumed. -/
theorem vacuum_derivative {c : ℝ} {z : ℝ → Q} {P : ℝ → Tensor R}
    {hs : ∀ t, Sym (P t)} {A T : Tensor R}
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), LatticeExact.Vacuum c (z t) (initial (z t) c (P t) (hs t)))
    (hq : MatJet (fun t => (g (z t)).q) A) (hP : MatJet P T) (M : R) (U : Vec R) :
    avg (pair T (motion (z 0) M U (initial (z 0) c (P 0) (hs 0)).P)) =
      avg (pair (momentumRate c (z 0) (P 0) (hs 0) M U) A) := by
  apply sub_eq_zero.mp
  apply (generator_hasDerivAt c z P hs M U hq hP).unique
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [hv] with t ht
  rw [generator,ht.normal,ht.shift,add_zero]

#print axioms Force.matJet_of_smooth
#print axioms Force.sym_jet
#print axioms Force.local_jet
#print axioms Force.physical_jet
#print axioms generator_hasDerivAt
#print axioms vacuum_derivative
end ADM.Quantum.TorusModuli.Hamilton
