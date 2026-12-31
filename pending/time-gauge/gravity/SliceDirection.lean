import SliceVariation

/-! # Preservation of the first-variation rule under differentiation -/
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

/-- A vector field on the embedding patch may involve spatial derivatives. -/
structure Direction (f : Frame) (S : Finset X) (U : Surface → Surface) : Prop where
  smooth : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : P → Surface} {p : P},
    Plot S Y p → Good f S (Y p) → Plot S (U ∘ Y) p
  first : ∀ {Y Z : ℝ → Surface}, Plot S Y 0 → Plot S Z 0 → Y 0 = Z 0 →
    Good f S (Y 0) → SameVelocity S Y Z →
    SameVelocity S (U ∘ Y) (U ∘ Z)

theorem Direction.regular (hu : Direction f S U) (hg : Good f S A) :
    Regular S V (U A) :=
  (hu.smooth (Plot.const (0:ℝ) hg.regular) hg).regular

theorem Direction.deform (f : Frame) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Direction f S (ADM.Slice.deform f N B) where
  smooth hy hg := hy.deform hg hn hb
  first hy hz he hg hv := hv.deform hy hz he hg hn hb

theorem Direction.const (f : Frame) {d : Surface} (hd : Regular S V d) :
    Direction f S (fun _ => d) where
  smooth _ _ := Plot.const _ hd
  first _ _ _ _ _ := fun _ _ => EventuallyEq.rfl

theorem Test.vary_first (h : Test f S F) (hu : Direction f S U)
    (hy : Plot S Y 0) (hz : Plot S Z 0) (he : Y 0 = Z 0)
    (hg : Good f S (Y 0)) (hv : SameVelocity S Y Z) :
    deriv (fun r => vary F (Y r) (U (Y r))) 0 =
    deriv (fun r => vary F (Z r) (U (Z r))) 0 := by
  have hg' : Good f S (Z 0) := he ▸ hg
  have ha := hu.smooth hy hg
  have hb := hu.smooth hz hg'
  refine (h.swap hy ha hg).trans (Eq.trans ?_ (h.swap hz hb hg').symm)
  apply EventuallyEq.deriv_eq
  have hl := Plot.line hg.regular (hu.regular hg) 0
  filter_upwards [hl.eventually_good (by simpa using hg)] with s hs
  exact h.first (hy.affine ha s) (hz.affine hb s) (by simp only [Function.comp_apply, he])
    hs (SameVelocity.affine hy ha hz hb hv (hu.first hy hz he hg hv) s)
#print axioms Direction.regular
#print axioms Direction.deform
#print axioms Direction.const
#print axioms Test.vary_first

end ADM.Slice
