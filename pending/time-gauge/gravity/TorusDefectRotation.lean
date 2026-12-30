import TorusSymbol
import TorusShort

/-! # Arbitrary independent mode rotations on the neutral sector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift Charge.occupationLaw Charge.omitted Charge.outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (Space)

variable (w : AllMode → ℝ) (θ : ℝ)
def phase (μ : AllOcc) := conj (character w θ μ)
theorem modulus (μ : AllOcc) : ‖phase w θ μ‖ = 1 := by
  rw [phase,RCLike.norm_conj]
  exact Complex.norm_exp_ofReal_mul_I _

def rotationOn (x : AntiWick.Infinite.Space) : AntiWick.Infinite.Space :=
  ⟨fun μ => phase w θ μ * x μ,by
    apply memℓp_gen
    simpa only [norm_mul,modulus,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x))⟩

theorem rotation_norm (x : AntiWick.Infinite.Space) : ‖rotationOn w θ x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (rotationOn w θ x),lp.norm_eq_tsum_rpow (by norm_num) x]
  have he (μ : AllOcc) : ‖rotationOn w θ x μ‖ = ‖x μ‖ := by
    change ‖phase w θ μ * x μ‖ = _
    rw [norm_mul,modulus,one_mul]
  simp only [he]

def rotation : ↥neutral →ₗᵢ[ℂ] ↥neutral where
  toFun x := ⟨rotationOn w θ x.val,fun μ hμ => by
    change phase w θ μ * x.val μ = 0
    rw [x.property μ hμ,mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext μ
    exact mul_add (phase w θ μ) (x.val μ) (y.val μ)
  map_smul' r x := by
    apply Subtype.ext
    apply lp.ext
    funext μ
    exact mul_left_comm (phase w θ μ) r (x.val μ)
  norm_map' x := rotation_norm w θ x.val

theorem entry (x : ↥neutral) (μ : AllOcc) :
    (rotation w θ x).val μ = phase w θ μ * x.val μ := rfl


theorem cancel (x : ↥neutral) : rotation w θ (rotation w (-θ) x) = x := by
  apply Subtype.ext
  apply lp.ext
  funext μ
  rw [entry,entry,← mul_assoc,phase,phase,← map_mul,character,character,← Complex.exp_add]
  simp

#print axioms modulus
#print axioms entry
#print axioms cancel

end ADM.Quantum.TorusAtlas.Clip.Defect
