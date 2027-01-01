import ForcedBase

/-! # Two lapse differences of the potential momentum -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 190000

def diff2 (P : R → Symbol.Field R) (a b f : R) : Symbol.Field R :=
  P (a*b*f) - a • P (b*f) - b • P (a*f) + (a*b) • P f

def potMom (u : Interaction) (Λ : ℝ) (z : Q) (f : R) : Symbol.Field R :=
  unpack (region.mom z (potentialDensity u Λ f))

theorem potMom_test (u : Interaction) (Λ : ℝ) (z : Q) (f : R)
    (p : Symbol.Field R) (hp : Sym p.1) :
    Symbol.test integral (potMom u Λ z f) p =
      (g z).dPotential (u.state z) Λ integral f p.1 p.2 := by
  rw [potMom,← pairing_pack,pack_unpack,derivative_test u Λ f z p hp]
  rfl

theorem potMom_sym (u : Interaction) (Λ : ℝ) (z : Q) (f : R) :
    Sym (potMom u Λ z f).1 := momentum_symmetric z _

#print axioms potMom_test
#print axioms potMom_sym
end ADM.Quantum.Forced
