import TorusResponseRay

/-! # Radial Taylor coefficients with homogeneous TT input

The linearized constraints are the same field-level identities as in
`LatticeChartLinearize`. Orthogonality now removes the homogeneous part
of the nonlinear correction as well as every nonconstant TT projection.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open LatticeLift LatticeReduced
open LatticeCharge (Site)
open EinsteinKinetic (MatJet)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000

variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)

open LatticeChart (first_sym first_trace first_div slopeT matrix_jets)
open Contact

theorem Chart.test_ray (r : ℝ) (x p : Coord S) {B : Tensor R} (bs : Sym B)
    (bt : pair delta B = 0) (bd : divT chart B = 0) (t : ℝ) :
    avg (pair B (u.P (ray r x p t))) = t * avg (pair B (dual r (field p))) := by
  rw [u.ray_P,pair_add,pair_rate,map_add,map_smul,smul_eq_mul,(u.complement _).cut B bs bt bd,
    add_zero]

theorem Chart.ray_tangent (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S)
    {T : Tensor R} (hT : MatJet (fun t => u.P (ray r x p t)) T) :
    T = dual r (field p) := by
  have h0 : u.P (ray r x p 0) = 0 := by rw [ray_zero,u.background_P h]
  have hs := first_sym hT (fun _ => u.sym _)
  have ht := first_trace (field_trig x) hT h0 ((2/c)*Real.exp (-r)) (by
    filter_upwards [h.ray x p,u.ray_core h x p] with t ht he
    rw [← he]
    exact u.scalar ht)
  have hd := first_div (field_trig x) hT h0 hs
    (fun j => Real.exp (-(2*r))*moment (r,x,p) j) (u.ray_flux h x p)
  let k := dual r (field p)
  have hk : Transverse k := (field_trig p).scale _
  let B := T - k
  have bs : Sym B := fun i j => congrArg₂ (· - ·) (hs i j) (hk.sym i j)
  have bt : pair delta B = 0 := by rw [show B = T-k from rfl,pair_sub,ht,hk.trace,sub_zero]
  have bd : divT chart B = 0 := by
    funext j
    change (∑ i, chart.d i (T i j - k i j)) = 0
    simp only [map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (hd.trans hk.div.symm) j)
  have hd' := (pair_jet (MatJet.const B) hT).base.average
  rw [zero_pair,zero_add] at hd'
  have hK : HasDerivAt (fun t => avg (pair B (u.P (ray r x p t)))) (avg (pair B k)) 0 := by
    have e : HasDerivAt (fun t : ℝ => t * avg (pair B k)) (avg (pair B k)) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const (avg (pair B k))
    exact e.congr_of_eventuallyEq (Eventually.of_forall (u.test_ray r x p bs bt bd))
  have hb : avg (pair B B) = 0 := by
    change avg (pair B (T-k)) = 0
    rw [pair_sub,map_sub,hd'.unique hK,sub_self]
  have e : packT B = 0 := by
    by_contra hn
    exact (LatticeTT.fields_positive hn).ne' ((LatticeLift.field_pair B B).trans hb)
  exact sub_eq_zero.mp (show B = 0 from congrArg (fun v => (unpack v).1) e)

def Chart.velocity (r : ℝ) (x p : Coord S) :=
  slopeT (fun t => u.P (ray r x p t)) (dual r (field p))

theorem Chart.velocity_zero (r : ℝ) (x p : Coord S) :
    u.velocity r x p 0 = dual r (field p) := by
  funext i j
  rw [Chart.velocity,slopeT,secant_zero]

theorem Chart.ray_jets (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    MatJet (fun t => u.P (ray r x p t)) (dual r (field p)) ∧
    ∃ B, MatJet (u.velocity r x p) B := by
  obtain ⟨T,B,hT,hB⟩ := matrix_jets (u.ray_regular h x p)
  obtain rfl := u.ray_tangent h x p hT
  exact ⟨hT,B,hB⟩


theorem Chart.factor_P (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (t : ℝ) :
    u.P (ray r x p t) = t • u.velocity r x p t := by
  by_cases ht : t = 0
  · rw [ht,ray_zero,u.background_P h,zero_smul]
  funext i j
  rw [Pi.smul_apply,Pi.smul_apply,Chart.velocity,slopeT,secant,if_neg ht,ray_zero,
    u.background_P h,Pi.zero_apply,Pi.zero_apply,sub_zero,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem Chart.flat_component (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (t : ℝ) :
    avg (pair (dual r (field p)) (u.velocity r x p t)) =
      avg (pair (dual r (field p)) (dual r (field p))) := by
  by_cases ht : t = 0
  · rw [ht,u.velocity_zero]
  have hk : Transverse (dual r (field p)) := (field_trig p).scale _
  have eq := u.test_ray r x p hk.sym hk.trace hk.div t
  rw [u.factor_P h,pair_rate,map_smul,smul_eq_mul] at eq
  exact mul_left_cancel₀ ht eq

theorem Chart.kinetic_jet (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    HasDerivAt (kineticFactor (field x) (u.velocity r x p))
      (kineticCubic (field x) (dual r (field p))) 0 := by
  obtain ⟨B,hB⟩ := (u.ray_jets h x p).2
  let k := dual r (field p)
  have hd := (pair_jet (MatJet.const k) hB).base.average
  rw [zero_pair,zero_add] at hd
  have h0 := hd.unique ((hasDerivAt_const (0:ℝ) (avg (pair k k))).congr_of_eventuallyEq
    (Eventually.of_forall (u.flat_component h x p)))
  have hk : Transverse k := (field_trig p).scale _
  change avg (pair (dual r (field p)) B) = 0 at h0
  simpa only [h0,mul_zero,add_zero] using
    kinetic_differential (field_trig x) (u.velocity_zero r x p) hk.trace hB

theorem Chart.rescaled {d : Input S} (hd : Inside s u.t d) :
    u.H d = Real.exp d.1 * reducedEnergy (u.core d) (u.P d) := by
  have he := u.energy hd
  rw [Chart.W,initial_energy,sub_right_comm] at he
  have e := congrArg avg (sub_eq_zero.mp he)
  rw [map_sub,map_smul,smul_eq_mul,pair_comm (g (u.z d)).q (u.P d)] at e
  rw [sq] at e
  have eq : reducedEnergy (u.z d) (u.P d) = (c/2) * avg (pair (u.P d) (g (u.z d)).q) := by
    rw [reducedEnergy,EinsteinVertex.action,kin,pair_comm (g (u.z d)).q (u.P d)]
    exact e
  rw [Chart.z,reducedEnergy_scale _ _ _ (u.sym d)] at eq
  rw [u.coefficient hd,eq,Chart.scaleMomentum,HJ.Flow.hubble]
  change -( -c/4) * (2 * avg (pair (u.P d) (u.q d))) = c/2 * avg (pair (u.P d) (u.q d))
  ring


def Chart.factor (r : ℝ) (x p : Coord S) (t : ℝ) :=
  Real.exp r * (kineticFactor (field x) (u.velocity r x p) t - curvatureFactor (field x) t)

theorem Chart.factorization (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), u.H (ray r x p t) = t^2 * u.factor r x p t := by
  filter_upwards [h.ray x p,u.ray_core h x p,curvature_factor (field_trig x).sym]
    with t ht he hq
  rw [u.rescaled ht,he,reducedEnergy,hq,u.factor_P h,Chart.factor]
  change Real.exp r * (avg (inv (field x) t * kin _ _ _) - _) = _
  rw [kin_scale_left,kin_scale_right,smul_smul,← sq,mul_smul_comm,map_smul,smul_eq_mul,
    kineticFactor]
  ring

theorem Chart.factor_zero (r : ℝ) (x p : Coord S) :
    u.factor r x p 0 = quadratic r (field x) (field p) := by
  have ht : pair delta (dual r (field p)) = 0 := by
    rw [dual,pair_rate,(field_trig p).trace,smul_zero]
  rw [Chart.factor,curvature_zero,kinetic_start _ (u.velocity_zero _ _ _) ht]
  rfl

theorem Chart.factor_derivative (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    HasDerivAt (u.factor r x p) (cubic r (field x) (field p)) 0 :=
  ((u.kinetic_jet h x p).sub (curvature_derivative (field_trig x))).const_mul (Real.exp r)

theorem Chart.quadratic_limit (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t => u.H (ray r x p t) / t^2) (𝓝[≠] 0)
      (𝓝 (quadratic r (field x) (field p))) := by
  rw [← u.factor_zero]
  refine ((u.factor_derivative h x p).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (u.factorization h x p)]
    with t ht he
  change t ≠ 0 at ht
  rw [he]
  field_simp

theorem Chart.cubic_limit (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t => (u.H (ray r x p t) - t^2 * quadratic r (field x) (field p)) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic r (field x) (field p))) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (u.factor_derivative h x p)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (u.factorization h x p)]
    with t ht he
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,u.factor_zero,he]
  field_simp


#print axioms Chart.ray_jets
#print axioms Chart.rescaled
#print axioms Chart.cubic_limit
end ADM.Quantum.TorusModuli
