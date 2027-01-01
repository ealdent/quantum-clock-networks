import ChernHelicityPath
import ChernHelicityExact

/-! Finite-amplitude checks independent of the Hessian calculation. The mode
relations apply where the stated straight perturbation is a positive metric.
They never use the fallback of the configuration curve outside that set. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open ShiftBound (partner partner_eval)

def Valid (v : Fields J) (t : ℝ) : Prop :=
  (flat 0).val + t • project region.flip v ∈ region.carrier

theorem eventually_valid (v : Fields J) : ∀ᶠ t in 𝓝 0, Valid v t :=
  region.near _ (flat 0).property v

private theorem unpack_direction (k : ℕ) (a b c d t : ℝ) :
    (unpack ((flat 0).val + t • project region.flip (direction k a b c d))).1 =
      Family.block 1 (quadrature k (t*a) (t*b)) (quadrature k (t*c) (t*d)) := by
  rw [direction,project_pack _ (transverse k a b c d).1]
  change (delta : Tensor R) + t • tensor k a b c d = _
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [delta,tensor,shear,Family.block,quadrature,mul_smul,smul_add,sub_eq_add_neg]

theorem direction_metric {k : ℕ} {a b c d t : ℝ} (hv : Valid (direction k a b c d) t) :
    (g (region.move (flat 0) (direction k a b c d) t)).q =
      Family.block 1 (quadrature k (t*a) (t*b)) (quadrature k (t*c) (t*d)) := by
  unfold Valid at hv
  rw [Region.move,dif_pos hv]
  exact unpack_direction k a b c d t

theorem read_mode {k : ℕ} {a b c d t : ℝ} (hv : Valid (direction k a b c d) t) :
    region.read (region.move (flat 0) (direction k a b c d) t) label =
      (t^2 * (k:ℝ)^3 * (a*d-b*c)) • (g (region.move (flat 0) (direction k a b c d) t)).w^2 := by
  rw [read_block _ (direction_metric hv) (axial_quadrature _ _ _) (axial_quadrature _ _ _),
    wronskian,mul_smul_comm,mul_one,show (k:ℝ)^3 * (t*a*(t*d)-t*b*(t*c)) =
      t^2 * (k:ℝ)^3 * (a*d-b*c) by ring]

theorem theta_mode {k : ℕ} {a b c d t : ℝ} (hv : Valid (direction k a b c d) t) :
    theta (direction k a b c d) t = t^2 * (k:ℝ)^3 * (a*d-b*c) *
      avg ((g (region.move (flat 0) (direction k a b c d) t)).w^2) := by
  change avg (region.read _ label) = _
  rw [read_mode hv,map_smul,smul_eq_mul]

/-- All linearly polarized quadratures have identically zero density. -/
theorem linear_zero {k : ℕ} {a b c d t : ℝ} (hv : Valid (direction k a b c d) t)
    (hl : a*d-b*c = 0) :
    region.read (region.move (flat 0) (direction k a b c d) t) label = 0 := by
  rw [read_mode hv,hl,mul_zero,zero_smul]

theorem theta_sine {k : ℕ} {a b t : ℝ} (hv : Valid (polarizedMode k a b) t) :
    theta (polarizedMode k a b) t = 0 := by
  rw [← direction_sine] at hv ⊢
  rw [theta_mode hv,zero_mul,mul_zero,sub_zero,mul_zero,zero_mul]

private theorem radius (k : ℕ) (t : ℝ) {e : ℝ} (he : e^2 = 1) (p : Point) :
    eval p (quadrature k (t*1) (t*0))^2 + eval p (quadrature k (t*0) (t*e))^2 = t^2 := by
  simp only [quadrature,map_add,map_smul,smul_eq_mul,mode_eval,partner_eval,mul_one,
    mul_zero,zero_mul,add_zero,zero_add,mul_pow,he]
  linear_combination t^2 * Real.sin_sq_add_cos_sq ((k:ℝ)*p 0)

theorem valid_circular (k : ℕ) {e t : ℝ} (he : e^2 = 1) :
    Valid (circular k e) t ↔ t^2 < 1 := by
  change Admissible (unpack ((flat 0).val +
    t • project region.flip (direction k 1 0 0 e))).1 ↔ _
  rw [unpack_direction]
  constructor
  · intro hv
    have hd := hv.2.2.2 0
    rw [Family.block_det,map_sub,map_pow,map_one,one_pow,map_add,map_pow,map_pow,
      radius k t he] at hd
    exact sub_pos.mp hd
  intro ht
  refine ⟨Family.block_sym _ _ _,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · change 0 < eval p 1
    rw [map_one]
    exact one_pos
  · change 0 < eval p (1*(1+quadrature k (t*1) (t*0)) - 0*0)
    rw [one_mul,zero_mul,sub_zero,map_add,map_one]
    nlinarith [radius k t he p,sq_nonneg (eval p (quadrature k (t*0) (t*e))),
      sq_nonneg (1 + eval p (quadrature k (t*1) (t*0)))]
  · rw [Family.block_det,map_sub,map_pow,map_one,one_pow,map_add,map_pow,map_pow,radius k t he]
    exact sub_pos.mpr ht

theorem theta_circular (k : ℕ) {e t : ℝ} (he : e^2 = 1) (ht : t^2 < 1) :
    theta (circular k e) t = t^2 * (k:ℝ)^3 * e / (1-t^2) := by
  have hv : Valid (direction k 1 0 0 e) t := (valid_circular k he).mpr ht
  let z := region.move (flat 0) (direction k 1 0 0 e) t
  have hi : (g z).w^2 = (1-t^2)⁻¹ • (1:R) := by
    have hd : (g z).w^2 * det (g z).q = 1 := by
      rw [← g_square,← sq,mul_comm,← mul_pow,(g z).volume,one_pow]
    apply eval_ext
    intro p
    have hr := congrArg (eval p) hd
    have eq : (g z).q = _ := direction_metric hv
    rw [eq,Family.block_det,map_mul,map_sub,map_pow,map_one,one_pow,map_add,map_pow,map_pow,
      radius k t he] at hr
    rw [map_smul,map_one,smul_eq_mul,mul_one]
    exact eq_inv_of_mul_eq_one_left hr
  rw [circular,theta_mode hv,one_mul,zero_mul,sub_zero,hi,map_smul,avg_one,smul_eq_mul,mul_one,
    div_eq_mul_inv]

#print axioms read_mode
#print axioms theta_mode
#print axioms theta_sine
#print axioms valid_circular
#print axioms theta_circular
end ADM.Quantum.Chern.Helicity
