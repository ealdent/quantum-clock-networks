import GowdyVolumeUVProduct
import GowdyVolumeUVLocal
import GowdyVolumeUVShortBase
import GowdyVolumeUVPhase

/-! # Phase convention for the opposite-momentum pair tower -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

def ground : Vacuum Oscillator := ⟨ket 0,ket_norm _⟩
abbrev Radiation := Space ground
def Ω : Radiation := Product.ket (Product.reference ground)

theorem vacuum_unit : ‖Ω‖ = 1 := Product.reference_norm ground

section Phase
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def phased (r : ℝ) (A : Op E) : Op E where
  toFun x := phase r • A x
  invFun y := A.symm (phase (-r) • y)
  left_inv x := by dsimp only; rw [smul_smul,← phase_add,neg_add_cancel,phase_zero,one_smul,
    LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by dsimp only; rw [LinearIsometryEquiv.apply_symm_apply,smul_smul,← phase_add,
    add_neg_cancel,phase_zero,one_smul]
  map_add' x y := by rw [map_add,smul_add]
  map_smul' c x := by rw [map_smul,smul_comm]; rfl
  norm_map' x := by change ‖phase r • A x‖ = ‖x‖; rw [norm_smul,phase_norm,one_mul,LinearIsometryEquiv.norm_map]

theorem phased_apply (r : ℝ) (A : Op E) (x : E) : phased r A x = phase r • A x := rfl

end Phase

/-- A value on the null momentum fibre is needed to make the product total. -/
def bare (k a b : ℝ) (n : ℕ) : Op Oscillator :=
  if k = 0 then LinearIsometryEquiv.refl ℂ Oscillator else localOp (omega k n) a b

/-- In addition to removing the instantaneous vacuum energy, cancel the
first non-summable term in the complex vacuum *phase*. -/
def dressed (k a b : ℝ) (n : ℕ) : Op Oscillator :=
  phased (-(theta (omega k n) a b)) (bare k a b n)

theorem theta_step (w a b c : ℝ) : theta w a b + theta w b c = theta w a c := by
  unfold theta
  ring

theorem bare_apply {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (x : Oscillator) :
    bare k a b n x = localOp (omega k n) a b x := by rw [bare,if_neg hk]

theorem bare_self (k a : ℝ) (n : ℕ) (x : Oscillator) : bare k a a n x = x := by
  unfold bare
  split
  · rfl
  exact localOp_self _ _ _

theorem bare_comp (k a b c : ℝ) (n : ℕ) (x : Oscillator) :
    bare k b c n (bare k a b n x) = bare k a c n x := by
  unfold bare
  split
  · rfl
  exact localOp_comp _ _ _ _ _

theorem dressed_self (k a : ℝ) (n : ℕ) (x : Oscillator) : dressed k a a n x = x := by
  rw [dressed,phased_apply,bare_self,theta,sub_self,zero_div,neg_zero,phase_zero,one_smul]

theorem dressed_comp (k a b c : ℝ) (n : ℕ) (x : Oscillator) :
    dressed k b c n (dressed k a b n x) = dressed k a c n x := by
  simp only [dressed,phased_apply,map_smul,bare_comp,smul_smul,← phase_add,
    ← neg_add,theta_step]

theorem dressed_zero (a b : ℝ) (n : ℕ) (x : Oscillator) : dressed 0 a b n x = x := by
  simp [dressed,phased_apply,bare,omega,theta,phase_zero]

theorem dressed_vac {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) :
    ⟪ground.val,dressed k a b n ground.val⟫_ℂ =
      phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b := by
  rw [dressed,phased_apply,inner_smul_right,bare_apply hk,ground]
  exact congrArg _ (localOp_overlap _ _ _)

#print axioms vacuum_unit
#print axioms phased_apply
#print axioms theta_step
#print axioms bare_apply
#print axioms bare_self
#print axioms bare_comp
#print axioms dressed_self
#print axioms dressed_comp
#print axioms dressed_zero
#print axioms dressed_vac

end ADM.Gowdy.VolumeUV
