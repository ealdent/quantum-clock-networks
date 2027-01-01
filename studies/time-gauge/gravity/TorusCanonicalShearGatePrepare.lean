import TorusCanonicalShearGateCoherent

/-! # Preparing the two phases by gravitational pair rotations -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}


def half : ℂ := (Real.sqrt (1/2) : ℝ)

theorem half_sq : half^2 = 1/2 := by
  rw [half,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

theorem half_mul : half*half = 1/2 := by rw [← sq,half_sq]
theorem half_conj : conj half = half := Complex.conj_ofReal _
theorem half_norm : ‖half‖^2 = 1/2 := by
  rw [half,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

theorem half_plus : ‖half‖^2+‖half‖^2 = 1 := by rw [half_norm];norm_num
theorem half_minus : ‖half‖^2+‖-half‖^2 = 1 := by rw [norm_neg];exact half_plus

def plus (i : Site) := input i half half
def minus (i : Site) := input i half (-half)

theorem plus_norm (i : Site) : ‖plus i‖ = 1 := input_unit i half_plus
theorem minus_norm (i : Site) : ‖minus i‖ = 1 := input_unit i half_minus

/-- A fixed neutral pair rotation and its inverse prepare the two phases.
There is no abstract extra history space in these preparations. -/
def rotate (i : Site) : End := half • (1+S i * Z i)

theorem rotate_mem (i : Site) : rotate i ∈ instruments :=
  instruments.smul_mem (instruments.add_mem instruments.one_mem
    (instruments.mul_mem (S_mem i) (Z_mem i))) half

theorem rotate_star (i : Site) : star (rotate i) = half • (1-S i * Z i) := by
  have e : Z i * S i = -(S i * Z i) := by rw [anti,neg_neg]
  have he : star (1:End) = (1:End) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_id
  rw [rotate,star_smul,Complex.star_def,half_conj,star_add (1:End) (S i * Z i),
    star_mul (S i) (Z i),(S_sa i).star_eq,(Z_sa i).star_eq,
    he,e,sub_eq_add_neg]

theorem rotate_unit (i : Site) : rotate i ∈ unitary End := by
  let A := S i * Z i
  have es : A*A = -1 := by
    rw [show A = S i * Z i from rfl,← mul_assoc,mul_assoc (S i) (Z i),
      show Z i*S i = -(S i*Z i) by rw [anti,neg_neg],
      mul_neg (S i) (S i*Z i),← mul_assoc,S_sq,one_mul,neg_mul (Z i) (Z i),Z_sq]
  have ep : (1-A)*(1+A) = 1 + 1 := by
    rw [sub_mul,one_mul,mul_add,mul_one,es]
    abel
  have em : (1+A)*(1-A) = 1 + 1 := by
    rw [add_mul,one_mul,mul_sub,mul_one,es]
    abel
  have ec : (1/2:ℂ) • ((1:End)+1) = 1 := by module
  rw [unitary.mem_iff,rotate_star]
  change (half • (1-A)) * (half • (1+A)) = 1 ∧ (half • (1+A)) * (half • (1-A)) = 1
  rw [sc_left,sc_right,sc_left,sc_right,smul_smul,smul_smul,half_mul,ep,em,ec]
  exact ⟨rfl,rfl⟩

theorem prepare_plus (i : Site) : rotate i vacuum = plus i := by
  rw [rotate,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,Z_ground,smul_add]
  rfl

theorem prepare_minus (i : Site) : (star (rotate i)) vacuum = minus i := by
  rw [rotate_star,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,Z_ground,smul_sub,
    minus,input,neg_smul,sub_eq_add_neg]

theorem plus_echo (i : Site) : fringe i (plus i) = 1 := by
  rw [plus,fringe_input,half_plus,half_conj,half_mul]
  norm_num

theorem minus_echo (i : Site) : fringe i (minus i) = 0 := by
  rw [minus,fringe_input,half_minus,half_conj,mul_neg,half_mul]
  norm_num

theorem swap_projection (i : Site) : IsStarProjection (fork (S i) 0) := by
  rw [Successive.fork,if_pos rfl]
  constructor
  · unfold IsIdempotentElem
    rw [sc_left,sc_right,add_mul,one_mul,mul_add,mul_one,S_sq]
    module
  · change star _ = _
    rw [star_smul,star_add (1:End) (S i),star_one,(S_sa i).star_eq]
    simp

#print axioms rotate_unit
#print axioms prepare_plus
#print axioms prepare_minus
#print axioms swap_projection
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
