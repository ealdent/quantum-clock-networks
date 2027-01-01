import TorusHamiltonForce

/-! # Einstein evolution in the chart must follow the scale field up to a mean translation -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open Response (metricRate)
variable {w : Input S} {N : R} {X : Vec R}
variable {γ : ℝ → Input S} {t : ℝ}

def test (d : Input S) (x : Coord S) : Tensor R :=
  Real.exp (2*d.1) • field x

theorem reading_derivative (h : HasDerivAt γ w t) (x : Coord S) :
    HasDerivAt (fun a => avg (pair (u.P (γ a)) (test (γ t) x)))
      (readingRate (γ t) w x) t := by
  let m : Input S →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun d => coordPair d.2.2 x
    map_add' := by
      intro y z
      simpa only [Prod.snd_add,one_smul,one_mul] using left 1 y.2.2 z.2.2 x
    map_smul' := by
      intro a y
      simpa only [Prod.smul_snd,zero_left,add_zero] using left a y.2.2 0 x }
  have hr : HasDerivAt (fun a => (γ a).1) w.1 t :=
    (lengthAngle S).hasFDerivAt.comp_hasDerivAt t h
  have he := (((hr.const_mul 2).const_sub (2*(γ t).1)).exp).mul
    (m.hasFDerivAt.comp_hasDerivAt t h)
  convert he using 1
  · funext a
    change _ = _ * coordPair (γ a).2.2 x
    rw [test,pair_rate,map_smul,smul_eq_mul,← u.test_P,← mul_assoc,← Real.exp_add,
      sub_add_cancel]
  · simp only [sub_self,Real.exp_zero,one_mul]
    change _ = -(2*w.1) * coordPair (γ t).2.2 x + coordPair w.2.2 x
    unfold readingRate
    ring


/-- Metric equation pointwise in space. The momentum equation is tested
only on the available TT metric directions, using the full ADM generator. -/
def TangentADM (γ : ℝ → Input S) (t : ℝ) (N : R) (X : Vec R) : Prop :=
  (∀ i j y, HasDerivAt (fun a => eval y (u.q (γ a) i j))
      (eval y (metricRate u (γ t) N X i j)) t) ∧
  ∀ x, HasDerivAt (fun a => avg (pair (u.P (γ a)) (test (γ t) x)))
    (-deriv (frozen u (γ t) N X x 0) 0) t

theorem path_projection (hd : Inside s u.t (γ t)) (h : HasDerivAt γ w t)
    (ha : TangentADM u γ t N X) : w = predicted u X (γ t) w.1 := by
  have hm : metricRate u (γ t) N X = u.tangent (γ t) w := by
    funext i j
    apply eval_ext
    exact fun y => (ha.1 i j y).unique (u.metric_derivative h hd i j y)
  apply (iff_predicted u hd hm).mp
  intro x
  have e := (reading_derivative u h x).unique (ha.2 x)
  rw [e,neg_neg]
  exact (force u hd hm x).differentiableAt.hasDerivAt

#print axioms reading_derivative
#print axioms path_projection

end ADM.Quantum.TorusModuli.Hamilton
