import GowdyMeasureEvents
import GowdyFock
import GowdyPair

/-! # Residual spatial translations of the countable paired tower

The reference vacuum is invariant at every site, so the product of
rotations exists for every angle sequence. The spatial translation
subgroup uses angle (i+1) δ at site i. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂ UV Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000

abbrev Sector := Space Position₂.h

def vacuumKet : Sector := ket (reference Position₂.h)

theorem unit : ‖vacuumKet‖ = 1 := reference_norm _

def rotate (θ : ℕ → ℝ) : Op Sector :=
  implement Position₂.h _ (rotation_restricted θ)

theorem rotate_ket (θ : ℕ → ℝ) (f : Word Position₂.h) :
    rotate θ (ket f) = ket (rotated θ f) :=
  implement_rotated θ (rotation_restricted θ) f

theorem rotate_vacuum (θ : ℕ → ℝ) : rotate θ vacuumKet = vacuumKet := by
  rw [vacuumKet,rotate_ket]
  apply congrArg ket
  exact Subtype.ext (funext fun i => R_vacuum (θ i))

theorem rotate_zero (x : Sector) : rotate 0 x = x := by
  have he : rotate 0 = LinearIsometryEquiv.refl ℂ Sector := by
    apply ket_ext
    intro f
    rw [rotate_ket,LinearIsometryEquiv.coe_refl,id_eq]
    apply congrArg ket
    exact Subtype.ext (funext fun i => R_zero (f.val i))
  rw [he]
  rfl

theorem rotate_add (θ φ : ℕ → ℝ) (x : Sector) :
    rotate (θ+φ) x = rotate θ (rotate φ x) := by
  have he : rotate (θ+φ) = (rotate φ).trans (rotate θ) := by
    apply ket_ext
    intro f
    simp only [LinearIsometryEquiv.trans_apply,rotate_ket]
    apply congrArg ket
    exact Subtype.ext (funext fun i => R_add (θ i) (φ i) (f.val i))
  rw [he]
  rfl

theorem rotation_deficit (θ : ℕ → ℝ) (i : ℕ) :
    deficit Position₂.h (fun j => R (θ j)) i = 0 := by
  rw [deficit,overlap]
  have hv : R (θ i) Position₂.h.val = Position₂.h.val := R_vacuum _
  rw [hv,vacuum_inner,Complex.one_re,sub_self]

theorem rotate_continuous (x : Sector) : Continuous (fun θ : ℕ → ℝ => rotate θ x) := by
  unfold rotate
  refine implement_continuous (X := ℕ → ℝ) Position₂.h
    (fun θ i => R (θ i)) rotation_restricted ?_ ?_ x
  · intro i y
    exact (R_continuous y).comp (continuous_apply i)
  · intro θ
    exact ⟨fun _ => 0,summable_zero,Eventually.of_forall fun φ i => (rotation_deficit φ i).le⟩

theorem rotate_joint :
    Continuous (fun z : (ℕ → ℝ) × Sector => rotate z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact joint_limit (U := fun u : (ℕ → ℝ) × Sector => rotate u.1) (V := rotate z.1)
    (x := fun u => u.2) (((rotate_continuous z.2).comp continuous_fst).tendsto z)
    (continuous_snd.tendsto z)

def angles (δ : ℝ) (i : ℕ) : ℝ := freq i * δ

def shift (δ : ℝ) : Op Sector := rotate (angles δ)

theorem shift_ket (δ : ℝ) (f : Word Position₂.h) :
    shift δ (ket f) = ket (rotated (angles δ) f) := rotate_ket _ _

theorem shift_vacuum (δ : ℝ) : shift δ vacuumKet = vacuumKet := rotate_vacuum _

theorem shift_zero (x : Sector) : shift 0 x = x := by
  have he : angles 0 = 0 := funext fun i => mul_zero (freq i)
  rw [shift,he,rotate_zero]

theorem shift_add (δ ε : ℝ) (x : Sector) : shift (δ+ε) x = shift δ (shift ε x) := by
  have he : angles (δ+ε) = angles δ + angles ε := funext fun i => mul_add (freq i) δ ε
  rw [shift,he,rotate_add]
  rfl

theorem shift_periodic : Function.Periodic shift (2*Real.pi) := by
  intro δ
  apply ket_ext
  intro f
  rw [shift_ket,shift_ket]
  apply congrArg ket
  apply Subtype.ext
  funext i
  have hp : Function.Periodic (fun a => R a (f.val i)) (2*Real.pi) := fun a => R_period a _
  have hi : freq i = ((i+1:ℕ):ℝ) := by simp [freq]
  change R (freq i * (δ+2*Real.pi)) (f.val i) = R (freq i * δ) (f.val i)
  rw [mul_add,hi]
  exact hp.nat_mul (i+1) _

theorem shift_continuous (x : Sector) : Continuous (fun δ => shift δ x) := by
  have ha : Continuous angles := continuous_pi fun i => continuous_const.mul continuous_id
  exact (rotate_continuous x).comp ha

theorem shift_joint : Continuous (fun z : ℝ × Sector => shift z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact joint_limit (U := fun u : ℝ × Sector => shift u.1) (V := shift z.1)
    (x := fun u => u.2) (((shift_continuous z.2).comp continuous_fst).tendsto z)
    (continuous_snd.tendsto z)

#print axioms rotate_add
#print axioms rotate_joint
#print axioms shift_periodic
#print axioms shift_joint
end ADM.Gowdy.Physical
