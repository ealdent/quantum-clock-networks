import SlicePlotDeform

/-! # A common differentiable domain for all lapse and shift generators -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

/-- The derivative on a plot depends only on the initial surface and the
spatial germs of its first velocity at the probes. -/
structure Test (f : Frame) (S : Finset X) (F : Surface → E) : Prop where
  smooth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → Surface} {p : P}, Plot S Y p → Good f S (Y p) →
      ContDiffAt ℝ ∞ (fun q => F (Y q)) p
  first : ∀ {Y Z : ℝ → Surface}, Plot S Y 0 → Plot S Z 0 → Y 0 = Z 0 →
    Good f S (Y 0) → SameVelocity S Y Z →
    deriv (fun r => F (Y r)) 0 = deriv (fun r => F (Z r)) 0

theorem Test.along (h : Test f S F) {r : ℝ} (hy : Plot S Y r) (hg : Good f S (Y r)) :
    DifferentiableAt ℝ (fun s => F (Y s)) r :=
  (h.smooth hy hg).differentiableAt (by simp)

theorem Test.const (f : Frame) (S : Finset X) (e : E) : Test f S (fun _ => e) where
  smooth _ _ := contDiffAt_const
  first _ _ _ _ _ := rfl

theorem Test.add (h : Test f S F) (k : Test f S H) :
    Test f S (fun A => F A + H A) where
  smooth hy hg := (h.smooth hy hg).add (k.smooth hy hg)
  first hy hz e hg hv := by
    have hg' := hg
    rw [e] at hg'
    rw [deriv_fun_add (h.along hy hg) (k.along hy hg),
      deriv_fun_add (h.along hz hg') (k.along hz hg'), h.first hy hz e hg hv,
      k.first hy hz e hg hv]

theorem Test.smul (h : Test f S F) (c : ℂ) :
    Test f S (fun A => c • F A) where
  smooth hy hg := (h.smooth hy hg).const_smul c
  first hy hz e hg hv := by
    have hg' := hg
    rw [e] at hg'
    rw [deriv_fun_const_smul c (h.along hy hg), deriv_fun_const_smul c (h.along hz hg'),
      h.first hy hz e hg hv]

def domain (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : Submodule ℂ (Surface → E) where
  carrier := {F | Test f S F}
  zero_mem' := Test.const _ _ _
  add_mem' h k := Test.add h k
  smul_mem' c _ h := Test.smul h c

/-- Evaluation at each surface sees the entire fiber. -/
def atSurface (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : Surface) : ↥(domain f S E) →ₗ[ℂ] E :=
  (LinearMap.proj A).comp (domain f S E).subtype

theorem atSurface_onto (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : Surface) : Function.Surjective (atSurface f S E A) :=
  fun e => ⟨⟨fun _ => e, Test.const _ _ _⟩,rfl⟩
#print axioms Test.along
#print axioms Test.const
#print axioms Test.add
#print axioms Test.smul
#print axioms atSurface_onto

end ADM.Slice
