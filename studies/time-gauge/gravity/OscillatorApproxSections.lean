import OscillatorApproxWeierstrass

/-! # The permitted finite tensor sections and their actual derivatives -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Exactly the additive closure of the sections p(σ) q with both factors
in the original HalfFock polynomial algebra. -/
inductive Section : (R → P) → Prop
  | atom (p q : P) : Section (fun σ => p.val σ • q)
  | add {F G} : Section F → Section G → Section (fun σ => F σ + G σ)

/-- A finite sum of fixed spatial profiles multiplied by products of
integrated linear profile tests. -/
inductive Cyl : (R → R) → Prop
  | const (f : R) : Cyl (fun _ => f)
  | add {F G} : Cyl F → Cyl G → Cyl (fun σ => F σ + G σ)
  | step (f : R) {F} : Cyl F → Cyl (fun σ => avg (f * σ) • F σ)

theorem Cyl.mul {F G : R → R} (a : Cyl F) (b : Cyl G) :
    Cyl (fun σ => F σ * G σ) := by
  induction a with
  | const f =>
    induction b with
    | const g => exact .const _
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
    | step g _ ih => simp only [mul_smul_comm]; exact .step g ih
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik
  | step g _ ih => simp only [smul_mul_assoc]; exact .step g ih

theorem Cyl.poly {F : R → R} (a : Cyl F) (p : Polynomial ℝ) :
    Cyl (fun σ => Polynomial.aeval (F σ) p) := by
  induction p using Polynomial.induction_on with
  | C b => simp only [Polynomial.aeval_C]; exact .const _
  | add _ _ ih ik => simp only [map_add]; exact .add ih ik
  | monomial n b ih =>
    simp only [pow_succ,←mul_assoc,map_mul,Polynomial.aeval_X]
    simpa only [map_mul] using ih.mul a

namespace Section
variable {F G : R → P}

theorem constant (p : P) : Section (fun _ => p) := by
  simpa only [lit_val,one_smul] using Section.atom (lit 1) p

theorem smul (z : ℂ) (h : Section F) : Section (fun σ => z • F σ) := by
  induction h with
  | atom p q => simpa only [smul_comm z] using Section.atom p (z • q)
  | add _ _ ih ik => simp only [smul_add]; exact .add ih ik

theorem times (p : P) (h : Section F) : Section (fun σ => p.val σ • F σ) := by
  induction h with
  | atom r q =>
    have e (σ : R) : (p*r).val σ = p.val σ * r.val σ := rfl
    simpa only [e,smul_smul] using Section.atom (p*r) q
  | add _ _ ih ik => simp only [smul_add]; exact .add ih ik

theorem apply (T : Module.End ℂ P) (h : Section F) : Section (fun σ => T (F σ)) := by
  induction h with
  | atom p q => simp only [map_smul]; exact .atom p _
  | add _ _ ih ik => simp only [map_add]; exact .add ih ik

theorem up {L : R → R} (h : Section F) (a : Cyl L) :
    Section (fun σ => rise (L σ) (F σ)) := by
  induction a with
  | const g => exact h.apply (rise g)
  | add _ _ ih ik => simp only [rise_add]; exact .add ih ik
  | step g _ ih =>
    simp only [rise_smul]
    exact ih.times (field g)

end Section

/-- This derivative is defined on the full ambient affine profile space. -/
def derivative (F : R → P) (σ r : R) : Space :=
  _root_.deriv (fun t : ℝ => embed (F (σ + t • r))) 0

theorem atom_derivative (p q : P) (σ r : R) :
    HasDerivAt (fun t : ℝ => embed (p.val (σ + t • r) • q))
      (embed ((d r p).val σ • q)) 0 := by
  have a := (HalfFock.deriv r σ p 0).smul_const (embed q)
  simpa only [zero_smul,add_zero,map_smul] using a

theorem Section.differentiable {F : R → P} (h : Section F) (σ r : R) :
    ∃ q : P, HasDerivAt (fun t : ℝ => embed (F (σ + t • r))) (embed q) 0 := by
  induction h with
  | atom p q => exact ⟨_,atom_derivative p q σ r⟩
  | add _ _ ih ik =>
    obtain ⟨a,r⟩ := ih
    obtain ⟨b,s⟩ := ik
    refine ⟨a+b,?_⟩
    simp only [map_add]
    exact r.add s

theorem derivative_atom (p q : P) (σ r : R) :
    derivative (fun τ => p.val τ • q) σ r = embed ((d r p).val σ • q) :=
  (atom_derivative p q σ r).deriv

#print axioms Cyl.poly
#print axioms Section.up
#print axioms Section.differentiable
#print axioms derivative_atom
end ADM.Quantum.HalfFock.Oscillator.Approx
