import SliceDirection

/-! # Invariant common domain of embedding derivatives -/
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

open scoped Classical

/-- Extension by zero away from the open patch makes the algebra an
equality of linear maps. No boundary derivative is used. -/
def delta (f : Frame) (S : Finset X) (U : Surface → Surface)
    (F : Surface → E) (A : Surface) :=
  if Good f S A then vary F A (U A) else 0

theorem delta_at (hg : Good f S A) (U : Surface → Surface) (F : Surface → E) :
    delta f S U F A = vary F A (U A) := if_pos hg

theorem delta_off (hg : ¬Good f S A) (U : Surface → Surface) (F : Surface → E) :
    delta f S U F A = 0 := if_neg hg

theorem delta_near {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → Surface} {p : P} (hy : Plot S Y p) (hg : Good f S (Y p))
    (U : Surface → Surface) (F : Surface → E) :
    (fun r => delta f S U F (Y r)) =ᶠ[𝓝 p] (fun r => vary F (Y r) (U (Y r))) :=
  (hy.eventually_good hg).mono fun _ h => delta_at h _ _

theorem Test.delta (h : Test f S F) (hu : Direction f S U) :
    Test f S (ADM.Slice.delta f S U F) where
  smooth hy hg := (h.vary_smooth hy (hu.smooth hy hg) hg).congr_of_eventuallyEq
    (delta_near hy hg _ _)
  first hy hz e hg hv := by
    have hg' := hg
    rw [e] at hg'
    rw [(delta_near hy hg U F).deriv_eq,(delta_near hz hg' U F).deriv_eq]
    exact h.vary_first hu hy hz e hg hv

theorem delta_add (hu : Direction f S U) (h : Test f S F) (k : Test f S H) :
    delta f S U (F + H) = delta f S U F + delta f S U H := by
  funext A
  rw [Pi.add_apply]
  by_cases hg : Good f S A
  · simp only [delta_at hg, vary, Pi.add_apply]
    exact deriv_fun_add (h.lineHas hg (hu.regular hg)).differentiableAt
      (k.lineHas hg (hu.regular hg)).differentiableAt
  simp only [delta_off hg, add_zero]

theorem delta_scale (hu : Direction f S U) (h : Test f S F) (z : ℂ) :
    delta f S U (z • F) = z • delta f S U F := by
  funext A
  rw [Pi.smul_apply]
  by_cases hg : Good f S A
  · simp only [delta_at hg, vary, Pi.smul_apply]
    exact deriv_fun_const_smul z (h.lineHas hg (hu.regular hg)).differentiableAt
  simp only [delta_off hg, smul_zero]

def derivative (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : Direction f S U) : Module.End ℂ ↥(domain f S E) where
  toFun F := ⟨delta f S U F.val, Test.delta F.property hu⟩
  map_add' F H := Subtype.ext (delta_add hu F.property H.property)
  map_smul' c F := Subtype.ext (delta_scale hu F.property c)

theorem derivative_apply (hu : Direction f S U) (F : ↥(domain f S E)) (A : Surface) :
    (derivative E hu F).val A = delta f S U F.val A := rfl
#print axioms delta_at
#print axioms delta_off
#print axioms delta_near
#print axioms Test.delta
#print axioms delta_add
#print axioms delta_scale
#print axioms derivative_apply

end ADM.Slice
