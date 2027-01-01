import LatticeShearMode

/-! # Translation stabilizers and the longitudinal pressure -/
noncomputable section
namespace ADM.Quantum.LatticeShear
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
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


variable {k : Lattice} {p : Coord S} {P : Tensor R}

theorem invariant_P (h : Inside 0 u.t ((0,0,p) : Input S)) (hp : Planar k p)
    (v : Point) (hv : phase k v = 0) : shifted v (u.P (0,0,p)) = u.P (0,0,p) := by
  have z : orbit v (0 : Coord S) = 0 := congrArg (fun a : Input S => a.2.1)
    (orbit_background v 0)
  have ep : orbit v p = p := by
    rw [← extract_field (orbit v p),field_orbit,hp.2 v hv,extract_field]
  have e : LatticeChart.action v ((0,0,p) : Input S) = (0,0,p) := by
    simp only [LatticeChart.action,ep,z]
  simpa only [e] using (u.orbit_P v h (e.symm ▸ h)).symm

theorem axis_rate (f : R) (x : Point) (i : I) (a : ℝ) :
    HasDerivAt (fun t : ℝ => eval (x+(t*a) • axis i) f)
      (eval x (chart.d i f)*a) 0 := by
  simpa only [Function.comp_def,zero_mul,zero_smul,add_zero,one_mul] using
    ((hasDerivAt_axis i f x (0*a)).comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a))

theorem axis_rule (h : ∀ v : Point, phase k v = 0 → shifted v P = P) (a b i j : I) :
    (k i:ℝ) • chart.d j (P a b) = (k j:ℝ) • chart.d i (P a b) := by
  apply eval_ext
  intro x
  have eq (t : ℝ) : eval (x+(t*(k i:ℝ)) • axis j) (P a b) =
      eval (x+(t*(k j:ℝ)) • axis i) (P a b) := by
    let v := (t*(k i:ℝ)) • axis j - (t*(k j:ℝ)) • axis i
    have ev : phase k v = 0 := by
      simp [v,phase,axis,mul_sub,Finset.sum_sub_distrib,mul_ite]
      ring
    have e := congrArg (fun A : Tensor R =>
      eval (x+(t*(k j:ℝ)) • axis i) (A a b)) (h v ev)
    simpa only [shifted,eval_translate,v,add_assoc,add_sub_cancel] using e
  have he := (axis_rate (P a b) x j (k i)).unique
    ((axis_rate (P a b) x i (k j)).congr_of_eventuallyEq (Eventually.of_forall eq))
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,mul_comm (k j:ℝ),he]

theorem along_zero (h : ∀ v : Point, phase k v = 0 → shifted v P = P)
    (hd : divT chart P = 0) (a j : I) : chart.d a (along k P j) = 0 := by
  have e : (∑ i, chart.d i (P i j)) = 0 := congrFun hd j
  simp only [along,map_sum,Derivation.map_smul]
  calc
    _ = ∑ i, (k a:ℝ) • chart.d i (P i j) :=
      Finset.sum_congr rfl fun i _ => axis_rule h i j i a
    _ = 0 := by rw [← Finset.smul_sum,e,smul_zero]

theorem gradient_constant {f : R} (h : ∀ i, chart.d i f = 0) :
    f = avg f • (1:R) := by
  have step (i : I) (x : Point) (t : ℝ) : eval (x+t • axis i) f = eval x f := by
    have e (r : ℝ) : HasDerivAt (fun a : ℝ => eval (x+a • axis i) f) 0 r := by
      simpa only [h,map_zero] using hasDerivAt_axis i f x r
    simpa only [zero_smul,add_zero] using is_const_of_deriv_eq_zero
      (fun a => (e a).differentiableAt) (fun a => (e a).deriv) t 0
  have e : f = eval 0 f • (1:R) := by
    apply eval_ext
    intro x
    have ex : (0:Point) + x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 = x := by
      funext i
      fin_cases i <;> simp [axis]
    rw [map_smul,map_one,smul_eq_mul,mul_one,← ex,step,step,step]
  have he := congrArg avg e
  rw [map_smul,avg_one,smul_eq_mul,mul_one] at he
  rw [he]
  exact e

theorem invariant_longitudinal (h : ∀ v : Point, phase k v = 0 → shifted v P = P)
    (hd : divT chart P = 0) :
    pair (longitudinal k) P = avg (pair (longitudinal k) P) • (1:R) := by
  apply gradient_constant
  intro a
  simp only [pair_along,map_sum,Derivation.map_smul,along_zero h hd,smul_zero,
    Finset.sum_const_zero]

#print axioms invariant_P
#print axioms invariant_longitudinal
end ADM.Quantum.LatticeShear
