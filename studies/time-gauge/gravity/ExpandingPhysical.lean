import ExpandingJoint

/-! # Joint equations and conserved inner products for regular conditional sections -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed P Space)
open HalfFock.Oscillator (generator generator_symmetric generator_vacuum)
open scoped InnerProductSpace ComplexConjugate
namespace Moving

inductive Direction (m c : ℝ) (z : Q) : Fields J → Module.End ℂ P → Prop
  | normal (N : R) : Direction m c z (ShapeTime.drift c N z) (generator m N)
  | spatial (X : Vec R) : Direction m c z ((tangent X).X z) (HalfFock.D X)

abbrev Family := Q → P

def Solves (m c : ℝ) (z : Q) (F : Family) :=
  ∀ ⦃v A⦄, Direction m c z v A → HasDerivAt (fun t => embed (F (line z v t)))
    ((-Complex.I) • embed (A (F z))) 0

def Invariant (m c : ℝ) (z : Q) (f : Q → ℂ) :=
  ∀ ⦃v A⦄, Direction m c z v A → HasDerivAt (fun t => f (line z v t)) 0 0

variable {m c : ℝ} {z : Q} {F G : Family} {v : Fields J} {A : Module.End ℂ P}

theorem Direction.symmetric (h : Direction m c z v A) (p q : P) :
    ⟪embed (A p),embed q⟫_ℂ = ⟪embed p,embed (A q)⟫_ℂ := by
  cases h with
  | normal N => exact generator_symmetric _ _ _ _
  | spatial X => exact HalfFock.symmetric_D _ _ _

theorem Reference.solves {U : Q → R} (h : Reference c U z) (hc : c ≠ 0) (m : ℝ) :
    Solves m c z (sectionP m c U) := by
  intro v A e
  cases e with
  | normal N => exact h.normal hc m N
  | spatial X => exact h.spatial_eq m X

theorem ground (m c : ℝ) (z : Q) : Solves m c z (fun _ => 1) := by
  intro v A h
  have e : A 1 = 0 := by
    cases h with
    | normal N => exact generator_vacuum _ _
    | spatial X => exact HalfFock.D_one _
  rw [e,map_zero,smul_zero]
  exact hasDerivAt_const _ _

theorem Solves.add (h : Solves m c z F) (k : Solves m c z G) :
    Solves m c z (fun y => F y + G y) := by
  intro v A e
  simp only [map_add,smul_add]
  exact (h e).add (k e)

theorem Solves.scale (h : Solves m c z F) {f : Q → ℂ} (k : Invariant m c z f) :
    Solves m c z (fun y => f y • F y) := by
  intro v A e
  have t := (k e).smul (h e)
  simp only [start,zero_smul,add_zero] at t
  simp only [map_smul,smul_comm (-Complex.I) (f z)]
  exact t

theorem Solves.constant (h : Solves m c z F) (b : ℂ) :
    Solves m c z (fun y => b • F y) := h.scale (fun _ _ _ => hasDerivAt_const _ _)

theorem Solves.inner (h : Solves m c z F) (k : Solves m c z G) :
    Invariant m c z (fun y => ⟪embed (F y),embed (G y)⟫_ℂ) := by
  intro v A e
  have a := (h e).inner ℂ (k e)
  simp only [start,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,
    e.symmetric,neg_mul,neg_add_cancel] at a
  exact a

#print axioms Reference.solves
#print axioms ground
#print axioms Solves.scale
#print axioms Solves.inner
end Moving

end ADM.Quantum.Response
