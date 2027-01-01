import LatticeTTMultiplier
import LatticeTTSquare
import LatticeTTNonlocal

/-! # Absolute tensor Hessian on the finite TT span

The actual Chern and ADM Hessians fix the same square. Positivity then
specifies a unique operator even among operators not assumed symmetric
or diagonal, without a choice of projection coordinates. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
variable {p : Lattice} {A : Tensor ℝ}

/-- Positive parity-even cubic response on the finite TT span. -/
def absolute : Module.End ℝ modeSpace := spectral (fun t => t^3)

theorem absolute_mode (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    absolute (standing hp ha r) = (freq p)^3 • standing hp ha r :=
  spectral_mode _ hp ha r

theorem absolute_positive {v : modeSpace} (hv : v ≠ 0) :
    0 < pairing (absolute v).val v.val :=
  spectral_positive (fun t => t^3) (fun _ ht => pow_pos ht _) hv

theorem absolute_symmetric (v w : modeSpace) :
    pairing (absolute v).val w.val = pairing v.val (absolute w).val :=
  spectral_symmetric _ v w

theorem absolute_square (x : modeSpace) :
    (absolute (absolute x)).val =
      region.hess (flat 0) Chern.label (region.hess (flat 0) Chern.label x.val) := by
  induction x using mode_induction with
  | step hp h r =>
    rw [absolute_mode,map_smul,absolute_mode,smul_smul,← pow_add,
      Submodule.coe_smul_of_tower,standing_val,chern_square h]
  | zero => simp
  | add x y h k => simp only [map_add,Submodule.coe_add,h,k]
  | smul t x h => simp only [map_smul,Submodule.coe_smul_of_tower,h]

theorem absolute_adm (x : modeSpace) :
    let U := region.hess (flat 0) (HJ.U 1)
    (absolute (absolute x)).val = (8:ℝ) • U (U (U x.val)) := by
  dsimp only
  induction x using mode_induction with
  | step hp h r =>
    rw [absolute_mode,map_smul,absolute_mode,smul_smul,← pow_add,
      Submodule.coe_smul_of_tower,standing_val,potential_hessian _ h,map_smul,
      map_smul,potential_hessian _ h,map_smul,potential_hessian _ h,← freq_sq]
    module
  | zero => simp
  | add x y h k => simp only [map_add,Submodule.coe_add,h,k,smul_add]
  | smul t x h =>
    simp only [map_smul,Submodule.coe_smul_of_tower,h]
    exact smul_comm _ _ _

theorem absolute_pairing (x : modeSpace) :
    HJ.hessianAt (flat 0) (HJ.pairAt 1 (HJ.ofLabel Chern.label) (HJ.ofLabel Chern.label)) x.val
      = (2:ℝ) • (absolute (absolute x)).val := by
  induction x using mode_induction with
  | step hp h r =>
    rw [absolute_mode,map_smul,absolute_mode,smul_smul,← pow_add,
      Submodule.coe_smul_of_tower,standing_val,paired_hessian h,smul_smul]
  | zero => simp
  | add x y h k => simp only [map_add,Submodule.coe_add,h,k,smul_add]
  | smul t x h =>
    simp only [map_smul,Submodule.coe_smul_of_tower,h]
    exact smul_comm _ _ _

private theorem vector_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (x y : E) : a^2 • x - a • y = -a • (y - a • x) := by
  module

private theorem unique_on_mode (B : Module.End ℝ modeSpace)
    (hB : ∀ x : modeSpace, 0 ≤ pairing (B x).val x.val)
    (x : modeSpace) (a : ℝ) (ha : 0 < a)
    (hs : B (B x) = (a^2) • x) : B x = a • x := by
  let y := B x - a • x
  have hy : B y = -a • y := by
    calc
      B y = B (B x) - B (a • x) := map_sub B (B x) (a • x)
      _ = a^2 • x - a • B x := by rw [hs,map_smul]
      _ = -a • y := vector_identity a x (B x)
  by_contra ne
  have h := hB y
  rw [hy,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (mode_positive (sub_ne_zero.mpr ne))).not_ge h

/-- Positivity and the square alone force the entire finite-span action. -/
theorem absolute_unique (B : Module.End ℝ modeSpace)
    (hB : ∀ x : modeSpace, 0 ≤ pairing (B x).val x.val)
    (h : ∀ x : modeSpace, (B (B x)).val =
      region.hess (flat 0) Chern.label (region.hess (flat 0) Chern.label x.val)) :
    B = absolute := by
  apply LinearMap.ext
  intro x
  induction x using mode_induction with
  | step hp ha r =>
    rw [absolute_mode]
    apply unique_on_mode B hB _ _ (pow_pos (freq_pos hp) 3)
    apply Subtype.ext
    rw [h,Submodule.coe_smul_of_tower,standing_val,chern_square ha,← pow_mul]
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul t x hx => rw [map_smul,map_smul,hx]

/-- Agreement even on quadratic measurements would violate finite
differential order on the full space of fields. -/
theorem absolute_nonlocal {B : Module.End ℝ (Fields J)}
    (hb : ∀ j, LocalHessian.Differential (fun v => B v j))
    (h : ∀ v : modeSpace, pairing (B v.val) v.val = pairing (absolute v).val v.val) : False := by
  apply no_local_cubic hb
  intro p A r hp ha hu
  have e := h (standing hp ha r)
  rw [absolute_mode,Submodule.coe_smul_of_tower,standing_val,map_smul,
    LinearMap.smul_apply,smul_eq_mul,normalized hp hu,mul_one] at e
  exact e

#print axioms absolute_square
#print axioms absolute_adm
#print axioms absolute_pairing
#print axioms absolute_unique
#print axioms absolute_nonlocal
end ADM.Quantum.LatticeTT
