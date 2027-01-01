import GowdyVolumeTrialBound
import GowdyVolumeRotorPhysical

/-! # A normalized cyclic state with at most quadratic interaction energy

The product is supported where both signed local field coordinates
have magnitude below two. It is independent of log area. The energy
estimate allows any positive field steps, any nonzero moduli and
arbitrary real values of the quantization parameter. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero m] [NeZero N] {δ η : ℝ}

def raw (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    fixed (lattice N m δ η hbar) :=
  ⟨product N m δ η,product_fixed N m δ η hbar⟩

theorem raw_ne (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    raw N m δ η hbar ≠ 0 :=
  fun h => product_ne N m δ η (congrArg Subtype.val h)

def state (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    fixed (lattice N m δ η hbar) :=
  unitVector (raw N m δ η hbar)

theorem state_norm (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    ‖state N m δ η hbar‖ = 1 :=
  unitVector_norm (raw_ne N m δ η hbar)

theorem state_apply (δ η hbar : ℝ) (c : Config N m) :
    (state N m δ η hbar).val c = (‖product N m δ η‖ : ℂ)⁻¹ *
      (amplitude δ η c : ℂ) := rfl

theorem state_support (hbar : ℝ) {c : Config N m}
    (h : (state N m δ η hbar).val c ≠ 0) (i : ZMod N) :
    |readQ δ i c| < 2 ∧ |readPsi η i c| < 2 := by
  rw [state_apply] at h
  exact product_support (δ := δ) (η := η) (c := c) (right_ne_zero_of_mul h) i

private theorem normalize_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : E} {D : ℝ} {B : E →L[ℂ] E} (hu : u ≠ 0) (h : (⟪u,B u⟫_ℂ).re ≤ D * ‖u‖^2) :
    (⟪unitVector u,B (unitVector u)⟫_ℂ).re ≤ D := by
  have hn := norm_pos_iff.mpr hu
  have he : (⟪u,B u⟫_ℂ).re =
      (⟪unitVector u,B (unitVector u)⟫_ℂ).re * ‖u‖^2 := by
    calc
      _ = (⟪(‖u‖ : ℂ) • unitVector u,B ((‖u‖ : ℂ) • unitVector u)⟫_ℂ).re := by
        rw [unitVector_smul]
      _ = _ := by
        rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
          Complex.re_ofReal_mul,Complex.re_ofReal_mul]
        ring
  rw [he] at h
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < ‖u‖^2)).mp h

theorem state_bound (N m : ℕ) [NeZero N] [NeZero m] (hbar b : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    (⟪state N m δ η hbar,(regulator N m δ η hbar).C b (state N m δ η hbar)⟫_ℂ).re ≤
      cost hbar b * (N:ℝ)^2 := by
  apply normalize_form (raw_ne N m δ η hbar)
  let A := lattice N m δ η hbar
  let y := raw N m δ η hbar
  change (⟪(y : Space N m),((physical A).C b y : Space N m)⟫_ℂ).re ≤ _
  rw [physical_C]
  exact product_bound hbar b hδ hη

theorem witness (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ y : fixed (lattice N m δ η hbar), ‖y‖ = 1 ∧ ∀ b : ℝ,
      (⟪y,(regulator N m δ η hbar).C b y⟫_ℂ).re ≤ cost hbar b * (N:ℝ)^2 :=
  ⟨state N m δ η hbar,state_norm N m δ η hbar,fun b => state_bound N m hbar b hδ hη⟩

#print axioms raw
#print axioms raw_ne
#print axioms state
#print axioms state_norm
#print axioms state_apply
#print axioms state_support
#print axioms state_bound
#print axioms witness

end ADM.Gowdy.VolumeTrial
