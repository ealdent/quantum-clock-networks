import AlgebraicPair

/-! # A common local criterion for fixed and metric-dependent shifts -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 180000

def Within (B : R) (X : region.calculus.Shift) : Prop :=
  ∀ s : R, s * B = 0 → ∀ z, Contact.fieldMult J s (X.X z) = 0

def Clear (B : R) (p : Wave) : Prop :=
  ∀ X, Within B X → Calculus.D X p = 0

theorem seed_clear (B : R) : Clear B seed := by
  intro X _
  apply Subtype.ext
  funext z
  rw [seed,Positivity.unit,Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z = 0
  simp [Domain.amp]

theorem velocity_value (X : region.calculus.Shift) (z : Q) (a : L) :
    region.calculus.value z (X.S a) = avg (region.velocity z a (X.X z)) := by
  rw [X.value,region.euler]
  rfl

theorem shift_action (X : region.calculus.Shift) (a : L) (p : Wave) (z : Q)
    (h : Calculus.D X p = 0) :
    (Calculus.D X (mult a p)).val z =
      -Complex.I * ((avg (region.velocity z a (X.X z)):ℂ) * p.val z) := by
  have e := LinearMap.congr_fun (shift_mult X a) p
  rw [br_apply,h,map_zero,sub_zero,LinearMap.smul_apply] at e
  rw [e,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mult_apply,velocity_value]

theorem Clear.outside {B s : R} {p : Wave} (hp : Clear B p) (hs : s * B = 0) (a : L) :
    Clear B (mult (region.constant s * a) p) := by
  intro X hx
  apply Subtype.ext
  funext z
  rw [shift_action _ _ _ _ (hp X hx),Region.velocity_mul,Region.velocity_const,
    Region.read_const,zero_mul,zero_add,
    preserves_zero (region.velocity_local z a s) (hx s hs z),map_zero,
    Complex.ofReal_zero,zero_mul,mul_zero]
  rfl

theorem Clear.free {B : R} {p : Wave} (h : Clear B p) : Free B p := by
  have e (f : R) : S B (B*f) p = 0 := h (deform B (B*f)) (fun _ hs => support_shift hs f)
  exact ⟨e _,e _⟩

#print axioms seed_clear
#print axioms velocity_value
#print axioms shift_action
#print axioms Clear.outside
#print axioms Clear.free
end ADM.Quantum.Algebraic
