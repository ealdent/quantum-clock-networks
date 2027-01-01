import TorusStaticKinGauge
import ADMVolumeSpatial
import LatticeShearPlanar
import TorusAtlasProjectDensity

/-! # Approximation by constant-metric Laplacians on the three-torus

Nonzero integer frequencies have strictly positive inverse-metric norm.
Only finite sums are inverted, so no estimate on series of inverse symbols
is required. -/
noncomputable section
namespace ADM.Quantum.TorusStaticKin
open TorusSpace Wheeler Finset
open LocalHessian (sine)
open LatticeTT (Lattice d_sine d_cosine)
open LatticeLift (Trig mean_sine)
open LatticeExact (center)
open scoped Matrix
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 850000

def symbol (J : Tensor R) (p : Lattice) : ℝ :=
  ∑ i, ∑ j, eval 0 (J i j) * (p i : ℝ) * (p j : ℝ)

theorem symbol_pos (z : Q) {p : Lattice} (hp : p ≠ 0) : 0 < symbol (g z).b p := by
  let v : I → ℝ := fun i => p i
  have hv : v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    exact fun h => Int.cast_ne_zero.mpr hi (congrFun h i)
  have h := (inverse_positive z 0).2 v hv
  rw [star_trivial] at h
  refine h.trans_eq ?_
  simp only [symbol,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply,v,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem constant_eval {a : R} (h : ∀ i, chart.d i a = 0) (x : Point) :
    eval x a = eval 0 a := by
  rw [LatticeShear.gradient_constant h]
  simp only [map_smul,map_one]

theorem lap_wave {J : Tensor R} (hc : ∀ i j k, chart.d k (J i j) = 0)
    (p : Lattice) (r : ℝ) :
    lap J (sine p r) = -symbol J p • sine p r := by
  apply eval_ext
  intro x
  have h (i j : I) : eval x (J i j) = eval 0 (J i j) := constant_eval (hc i j) x
  simp only [lap,pair,hess,jac,grad,d_sine,Derivation.map_smul,d_cosine,map_sum,map_mul,
    map_smul,smul_eq_mul,h,symbol,neg_mul,sum_mul,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem lap_add (J : Tensor R) (a b : R) : lap J (a+b) = lap J a + lap J b := by
  simp only [lap,pair,hess,jac,grad,map_add,mul_add,sum_add_distrib]

theorem lap_smul (J : Tensor R) (t : ℝ) (a : R) : lap J (t • a) = t • lap J a := by
  simp only [lap,pair,hess,jac,grad,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]

theorem solve_trig (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    {a : R} (ha : Trig a) : ∃ f, Trig f ∧ lap (g z).b f = center a := by
  induction ha with
  | one =>
    refine ⟨0,Trig.zero,?_⟩
    simp [lap,pair,hess,jac,grad,center,avg_one]
  | wave p hp r =>
    refine ⟨_,(Trig.wave p hp r).scale (-symbol (g z).b p)⁻¹,?_⟩
    rw [lap_smul,lap_wave (inverse_constant z hq),smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.mpr (symbol_pos z hp).ne'),one_smul,
      center,mean_sine hp,zero_smul,sub_zero]
  | add _ _ ha hb =>
    obtain ⟨f,hf,ef⟩ := ha
    obtain ⟨u,hu,eu⟩ := hb
    refine ⟨_,hf.add hu,?_⟩
    rw [lap_add,ef,eu,center,center,center,map_add,add_smul]
    abel
  | scale t _ ha =>
    obtain ⟨f,hf,ef⟩ := ha
    refine ⟨_,hf.scale t,?_⟩
    rw [lap_smul,ef,center,center,smul_sub,smul_smul,map_smul,smul_eq_mul]

theorem residual_identity (t a : R) :
    avg ((t - center a)^2) = avg ((t-a)^2) + (avg t)^2 - (avg (t-a))^2 := by
  have e : (t - center a)^2 =
      (t-a)^2 + (avg a • (t-a) + avg a • (t-a)) + (avg a)^2 • (1:R) := by
    simp only [center,Algebra.smul_def,map_pow]
    ring
  rw [e]
  simp only [map_add,map_smul,smul_eq_mul,avg_one,map_sub]
  ring

theorem approximate (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (t : R) {ε : ℝ} (he : 0 < ε) :
    ∃ f, Trig f ∧ avg ((t - lap (g z).b f)^2) ≤ (avg t)^2 + ε := by
  obtain ⟨a,ha,hx⟩ := TorusAtlas.Project.uniform_approximation t (Real.sqrt_pos.mpr he)
  obtain ⟨f,hf,ef⟩ := solve_trig z hq ha
  have h : avg ((t-a)^2) ≤ avg (ε • (1:R)) := by
    apply LatticeGauge.compare
    intro x
    rw [map_pow,map_sub,map_smul,map_one,smul_eq_mul,mul_one,← sq_abs,abs_sub_comm]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hx x).le 2).trans_eq (Real.sq_sqrt he.le)
  rw [map_smul,avg_one,smul_eq_mul,mul_one] at h
  refine ⟨f,hf,?_⟩
  rw [ef,residual_identity]
  linarith only [h,sq_nonneg (avg (t-a))]

#print axioms symbol_pos
#print axioms lap_wave
#print axioms solve_trig
#print axioms approximate
end ADM.Quantum.TorusStaticKin
