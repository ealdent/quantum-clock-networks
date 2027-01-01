import HalfClassificationRay
import TwoTransport

/-!
# The stationary scalar channel at zero cosmological term

The potential and its first scalar derivative vanish at a fixed
background. The domain keeps the negative weights and the two
top families, the bare scalar and the potential.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

def identity : Interaction := Interaction.variableField

structure Critical (u : Interaction) : Prop where
  value : region.read (flat 0) u.val = 0
  slope : region.read (flat 0) u.slope = 0

theorem quartic_critical (m k : ℝ) : Critical (Interaction.quartic m k) := by
  constructor
  · rw [Interaction.quartic_val,flat_phi]
    simp
  simp [Interaction.quartic,Interaction.plus,Interaction.product,Interaction.const,
    Interaction.variableField]

def Admits (u : Interaction) (a : L) := Half.Allowed identity a ∨ Half.Allowed u a

abbrev Test (u : Interaction) := ↥(domain (Admits u))

variable {u : Interaction} {a b : L}

theorem low (u : Interaction) (ha : Low a) : Admits u a := .inl (.inl ha)
theorem clock (u : Interaction) (f : R) : Admits u (generator identity f) :=
  .inl (Half.generator_allowed _ _)
theorem energy (u : Interaction) (f : R) : Admits u (generator u f) :=
  .inr (Half.generator_allowed _ _)

theorem Admits.bound (ha : Admits u a) : ∃ d : ℝ, d ≤ 3/4 ∧ d ≠ 0 ∧ Eigen a d :=
  ha.elim Half.Allowed.bound Half.Allowed.bound

theorem Admits.cross (ha : Admits u a) (hb : Admits u b) (N : R) :
    Low (Half.halfGamma N a b) := by
  obtain ⟨c,hc,_,e⟩ := ha.bound
  obtain ⟨d,hd,_,g⟩ := hb.bound
  exact ⟨_,by linarith,Half.gamma_weight e g N⟩

def scalarSection (u : Interaction) : P →ₗ[ℂ] Test u :=
  (Submodule.inclusion (domain_mono fun _ => Or.inl)).comp (Half.sectionMap identity)

theorem scalar_at (u : Interaction) (p : P) (z : Q) :
    (scalarSection u p).val.val z = p.val (region.read z halfDensity * phi z) := by
  have e : Half.actual identity z = region.read z halfDensity * phi z := by
    rw [Half.actual,map_mul]
    rfl
  rw [← e]
  exact Half.section_val _ _ _

theorem scalar_one (u : Interaction) : scalarSection u 1 = start _ := by
  erw [scalarSection,LinearMap.comp_apply,Half.section_one]
  rfl

theorem scalar_field (u : Interaction) (f : R) (p : P) :
    scalarSection u (HalfFock.field f * p) = Weight.insert (clock u f) (scalarSection u p) := by
  erw [scalarSection,LinearMap.comp_apply,Half.section_step (Half.generator_allowed identity f) rfl]
  rfl

#print axioms quartic_critical
#print axioms Admits.cross
#print axioms scalar_at
#print axioms scalar_field
end ADM.Quantum.Stationary
