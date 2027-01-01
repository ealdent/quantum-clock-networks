import GowdyVolumeRotorConfig

/-! # A concrete two-polarization lattice

The q and ψ meshes have spacings δ and η. Both site momentum densities
include division by the spatial spacing. The coefficient hbar enters
the two centered differences. No continuum limit is assumed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3200

def lattice (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    Lattice N (Space N m) where
  q i := diagonal (readQ δ i)
  p i := momentum δ hbar i (1,0)
  ψ i := diagonal (readPsi η i)
  M i := momentum η hbar i (0,1)
  up i := diagonal (fun c => Real.exp (readQ δ i c))
  down i := diagonal (fun c => Real.exp (-readQ δ i c))
  turn := turn N m
  period := turn_period
  p_sa _ := center_sa _ _
  up_down i x := by
    ext c
    rw [diagonal_apply,diagonal_apply,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  q_turn _ _ := by ext c; rfl
  p_turn i x := momentum_covariant δ hbar i (1,0) x
  ψ_turn _ _ := by ext c; rfl
  M_turn i x := momentum_covariant η hbar i (0,1) x
  up_turn _ _ := by ext c; rfl
  down_turn _ _ := by ext c; rfl

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem q_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).q i x c = (readQ δ i c : ℂ) * x c := rfl

theorem ψ_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).ψ i x c = (readPsi η i c : ℂ) * x c := rfl

theorem up_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).up i x c = (Real.exp (readQ δ i c) : ℂ) * x c := rfl

theorem down_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).down i x c = (Real.exp (-readQ δ i c) : ℂ) * x c := rfl

theorem p_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).p i x c = -Complex.I * (factor N δ hbar : ℂ) *
      (x (c + kick i (1,0)) - x (c - kick i (1,0))) :=
  momentum_apply δ hbar i _ x c

theorem M_apply (i : ZMod N) (x : Space N m) (c : Config N m) :
    (A).M i x c = -Complex.I * (factor N η hbar : ℂ) *
      (x (c + kick i (0,1)) - x (c - kick i (0,1))) :=
  momentum_apply η hbar i _ x c

theorem q_sa (i : ZMod N) : IsSelfAdjoint ((A).q i) := diagonal_sa (readQ δ i)

theorem ψ_sa (i : ZMod N) : IsSelfAdjoint ((A).ψ i) := diagonal_sa (readPsi η i)

theorem p_sa (i : ZMod N) : IsSelfAdjoint ((A).p i) := (A).p_sa i

theorem M_sa (i : ZMod N) : IsSelfAdjoint ((A).M i) := center_sa _ _

theorem up_sa (i : ZMod N) : IsSelfAdjoint ((A).up i) := diagonal_sa _

theorem down_sa (i : ZMod N) : IsSelfAdjoint ((A).down i) := diagonal_sa _

theorem up_exp (i : ZMod N) : (A).up i = NormedSpace.exp ℂ ((A).q i) :=
  diagonal_exp (readQ δ i)

theorem down_exp (i : ZMod N) : (A).down i = NormedSpace.exp ℂ (-(A).q i) := by
  change diagonal (fun c : Config N m => Real.exp (-readQ δ i c)) =
    NormedSpace.exp ℂ (-diagonal (readQ δ i))
  rw [← diagonal_neg]
  exact diagonal_exp _

theorem down_up (i : ZMod N) (x : Space N m) : (A).down i ((A).up i x) = x := by
  ext c
  rw [down_apply,up_apply,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem uniform_fixed : uniform (Config N m) ∈ fixed A :=
  pull_uniform (rotate 1)

theorem p_uniform (i : ZMod N) : (A).p i (uniform (Config N m)) = 0 :=
  center_uniform _ _

theorem M_uniform (i : ZMod N) : (A).M i (uniform (Config N m)) = 0 :=
  center_uniform _ _

def flat (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) : fixed (lattice N m δ η hbar) :=
  ⟨uniform _,uniform_fixed δ η hbar⟩

theorem flat_ne : flat N m δ η hbar ≠ 0 := fun e =>
  uniform_ne_zero (ι := Config N m) (congrArg Subtype.val e)

#print axioms lattice
#print axioms q_apply
#print axioms ψ_apply
#print axioms up_apply
#print axioms down_apply
#print axioms p_apply
#print axioms M_apply
#print axioms q_sa
#print axioms ψ_sa
#print axioms p_sa
#print axioms M_sa
#print axioms up_sa
#print axioms down_sa
#print axioms up_exp
#print axioms down_exp
#print axioms down_up
#print axioms uniform_fixed
#print axioms p_uniform
#print axioms M_uniform
#print axioms flat
#print axioms flat_ne
end ADM.Gowdy.VolumeRotor
