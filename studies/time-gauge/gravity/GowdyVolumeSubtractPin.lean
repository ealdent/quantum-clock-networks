import GowdyVolumeRotorPotential
import GowdyVolumeSubtractFloor
import GowdyVolumeGraphEscape

/-! # A physical test for any scalar subtraction

The configuration with both fields pinned to zero is fixed by spatial
rotation. Testing two steps away in the q field removes every diagonal
term and every one-step transition. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open VolumeRotor VolumeGraph VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m]

def pin (N m : ℕ) [NeZero N] [NeZero m] : Space N m := EuclideanSpace.single 0 1

theorem pin_zero : pin N m 0 = 1 := by simp [pin]

theorem pin_vanish {c : Config N m} {i : ZMod N} (h : (c i).1 ≠ 0) : pin N m c = 0 := by
  have he : c ≠ 0 := fun e => h (by rw [e]; rfl)
  rw [pin,EuclideanSpace.single_apply,if_neg he]

theorem pin_norm : ‖pin N m‖ = 1 := by rw [pin,EuclideanSpace.norm_single,norm_one]

def pinned (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    fixed (lattice N m δ η hbar) := by
  refine ⟨pin N m,?_⟩
  change turn N m (pin N m) = pin N m
  ext c
  have he : rotate (1:ZMod N) c = (0 : Config N m) ↔ c = 0 :=
    (rotate (1:ZMod N)).injective.eq_iff (a := c) (b := (0 : Config N m))
  simp only [turn_apply,pin,EuclideanSpace.single_apply,he]

theorem pinned_norm (δ η hbar : ℝ) : ‖pinned N m δ η hbar‖ = 1 := pin_norm

def probe (i : ZMod N) : Config N m := kick i (1,0) + kick i (1,0)

omit [NeZero N] [NeZero m] in
private theorem small_nonzero {n : ℕ} (h : 0 < n) (hm : n < m) :
    (n : ZMod m) ≠ 0 := fun e =>
  hm.not_ge (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).mp e))

omit [NeZero N] [NeZero m] in
theorem probe_at (i : ZMod N) : ((probe i : Config N m) i).1 = 2 := by
  simp [probe,kick_apply,one_add_one_eq_two]

theorem pin_probe (hm : 5 ≤ m) (i : ZMod N) : pin N m (probe i) = 0 := by
  apply pin_vanish (i := i)
  rw [probe_at]
  simpa using small_nonzero (m := m) (n := 2) (by decide) (by omega)

theorem pin_single (hm : 5 ≤ m) (i j : ZMod N) :
    pin N m (probe i + kick j (1,0)) = 0 ∧ pin N m (probe i - kick j (1,0)) = 0 := by
  have h₁ : (1 : ZMod m) ≠ 0 := by
    simpa using small_nonzero (m := m) (n := 1) (by decide) (by omega)
  have h₂ : (2 : ZMod m) ≠ 0 := by
    simpa using small_nonzero (m := m) (n := 2) (by decide) (by omega)
  have h₃ : (3 : ZMod m) ≠ 0 := by
    simpa using small_nonzero (m := m) (n := 3) (by decide) (by omega)
  constructor <;> apply pin_vanish (i := i) <;>
    simp only [Pi.add_apply,Pi.sub_apply,Prod.fst_add,Prod.fst_sub,probe_at,kick_apply]
  · by_cases h : i = j
    · rw [if_pos h]; norm_num; exact h₃
    · rw [if_neg h]; simpa using h₂
  · by_cases h : i = j
    · rw [if_pos h]; norm_num; exact h₁
    · rw [if_neg h]; simpa using h₂

theorem pin_double (hm : 5 ≤ m) (i j : ZMod N) :
    pin N m (probe i + kick j (1,0) + kick j (1,0)) = 0 ∧
    pin N m (probe i - kick j (1,0) - kick j (1,0)) = if j = i then 1 else 0 := by
  have h₂ : (2 : ZMod m) ≠ 0 := by
    simpa using small_nonzero (m := m) (n := 2) (by decide) (by omega)
  have h₄ : (4 : ZMod m) ≠ 0 := by
    simpa using small_nonzero (m := m) (n := 4) (by decide) (by omega)
  constructor
  · apply pin_vanish (i := i)
    simp only [Pi.add_apply,Prod.fst_add,probe_at,kick_apply]
    by_cases h : i = j
    · rw [if_pos h]; norm_num; exact h₄
    · rw [if_neg h]; simpa using h₂
  by_cases h : j = i
  · subst j
    rw [if_pos rfl,probe,add_sub_cancel_right,sub_self,pin_zero]
  rw [if_neg h]
  apply pin_vanish (i := i)
  simp only [Pi.sub_apply,Prod.fst_sub,probe_at,kick_apply,if_neg (Ne.symm h)]
  simpa using h₂

#print axioms pin
#print axioms pin_zero
#print axioms pin_vanish
#print axioms pin_norm
#print axioms pinned
#print axioms pinned_norm
#print axioms probe
#print axioms probe_at
#print axioms pin_probe
#print axioms pin_single
#print axioms pin_double

end ADM.Gowdy.VolumeSubtract
