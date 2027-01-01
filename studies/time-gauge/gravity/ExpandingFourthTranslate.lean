import ExpandingFourthVelocity

/-! # Constant scalar translations of the normal operator -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem translate_kinetic (r : R) : br translateScalar (kinetic r) = 0 := by
  rw [translateScalar,left_smul,show NormalField.slide 1 = vertical (region.constant 1) from rfl,
    translation_comm (basic_const 1),smul_zero]

theorem full_kernel_static (z : Q) (r : R) (p : Fields J) :
    (lapseKernel (Half.lapse r)).dA z ((NormalField.slide 1).X z) p = 0 := by
  let v := (NormalField.slide 1).X z
  have h : region.velocity z (Half.lapse r) v = 0 := by
    rw [show v = vert 1 from NormalField.slide_X z 1]
    exact basic_lapse r z 1
  change (kernel (region.read z (Half.lapse r))).dA z v p +
    (kernel (region.velocity z (Half.lapse r) v)).A z p = 0
  rw [h,scale_kernel_diff,scale_kernel]
  unfold v
  rw [NormalField.vertical_kernel]
  funext j
  change _ * (0:R) + 0 * _ = 0
  rw [mul_zero,zero_mul,zero_add]

theorem translate_halfK (r : R) : br translateScalar (Half.halfK r) = 0 := by
  let u := Interaction.const 0
  let m := normal u 0 0
  let n := region.normal (lapseKernel (Half.lapse r)) 0
  have zeroA (z : Q) (p : Fields J) : m.A z p = 0 := by
    change (kernel 0).A z p = 0
    rw [scale_kernel 0]
    funext j
    exact zero_mul _
  have e : br (Calculus.D (NormalField.slide 1)) (Half.halfK r) = Complex.I • H u 0 0 := by
    refine Calculus.DH region.locality (NormalField.slide 1) n m ?_ ?_
    · intro z a b
      simp only [NormalField.slide_dX,zeroA,map_zero]
      change pairing _ ((lapseKernel (Half.lapse r)).dA z ((NormalField.slide 1).X z) _) -
        (0:ℝ) - 0 = -0
      rw [full_kernel_static,map_zero,sub_zero,sub_zero,neg_zero]
    · intro z
      change pairing (region.mom z 0) _ = -region.calculus.value z (potentialDensity u 0 0)
      rw [← region.euler,zero_velocity,map_zero]
      simp only [potentialDensity,map_zero,zero_mul,value_zero,neg_zero]
  rw [translateScalar,left_smul,e,H_zero,smul_zero,smul_zero]

theorem translate_gravity (r : R) : br translateScalar (gravity r) = 0 := by
  rw [gravity,right_sub,translate_halfK,translate_kinetic]
  abel

theorem translate_source (Λ : ℝ) (r : R) : br translateScalar (source Λ r) = 0 := by
  have h : Geometry (Weight.smearedHalf r) := by
    intro z p
    apply congrArg avg
    rw [Weight.smearedHalf,map_mul,Region.read_const,map_mul,Region.read_const]
    exact congrArg (r * ·) (fixed_sigma z p)
  rw [source,coeffOp,right_smul,translateScalar,left_smul,
    show NormalField.slide 1 = vertical (region.constant 1) from rfl,
    h.vertical_null,smul_zero,smul_zero]

theorem translate_curve (r : R) : br translateScalar (mult (curve r)) = 0 := by
  rw [translateScalar,left_smul,show NormalField.slide 1 = vertical (region.constant 1) from rfl,
    (curve_geom r).vertical_null,smul_zero]

theorem projected_scaled {u : Interaction} {κ b d : ℝ} (h : Model u κ b d) (t Λ : ℝ) :
    projectScalar (scaled t u Λ 1) = 0 := by
  apply project_of_zero
  intro z
  simp only [testAt,normal_eq h,source,core,mass,cubic,remnant,gravity,fourth,left_add,
    left_sub,left_smul,commute_coeff,br_mult,smul_zero,zero_add,add_zero,br_apply,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,mult_seed,
    kinetic_atom,kinetic_seed,Half.halfK_seed,Half.halfK_atom,map_zero,
    show (0:Wave) - 0 = 0 by abel]
  rfl

theorem projected_scaled_br {u : Interaction} {κ b d : ℝ} (h : Model u κ b d)
    (t Λ : ℝ) (a : L) :
    projectScalar (br (scaled t u Λ 1) (mult a)) = br translateScalar (mult a) := by
  simp only [normal_eq h,source,core,mass,cubic,remnant,fourth,left_add,left_smul,
    commute_coeff,br_mult,smul_zero,zero_add,add_zero,map_add,map_smul,
    projected_kinetic,projected_gravity]

#print axioms full_kernel_static
#print axioms translate_halfK
#print axioms translate_source
#print axioms projected_scaled
#print axioms projected_scaled_br

end ADM.Quantum.Response.Fourth
