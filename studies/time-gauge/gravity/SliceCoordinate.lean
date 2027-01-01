import SliceHypersurface
import SliceSymbol

/-! # Surface evaluation multipliers preserve the invariant domain -/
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

variable {x : X}

def reading (A : Surface) (x : X) (l : V →L[ℝ] ℝ) (B : Surface) := l (B x) - l (A x)

theorem reading_plot (hy : Plot S Y 0) (A : Surface) (hx : x ∈ S)
    (l : V →L[ℝ] ℝ) :
    HasDerivAt (fun r => reading A x l (Y r)) (l (speed Y 0 x)) 0 :=
  (l.hasFDerivAt.comp_hasDerivAt 0 (hy.point_deriv hx).self_of_nhds).sub_const _

theorem Test.multiply (h : Test f S F) (A : Surface) (hx : x ∈ S)
    (l : V →L[ℝ] ℝ) : Test f S (fun B => reading A x l B • F B) where
  smooth hy hg :=
    ((l.contDiff.contDiffAt.comp _ (hy.apply hx)).sub contDiffAt_const).smul (h.smooth hy hg)
  first := by
    intro Y Z hy hz he hg hv
    have hh : Good f S (Z 0) := he ▸ hg
    have hd := ((reading_plot hy A hx l).smul (h.along hy hg).hasDerivAt).deriv
    have he' := ((reading_plot hz A hx l).smul (h.along hz hh).hasDerivAt).deriv
    refine hd.trans (Eq.trans ?_ he'.symm)
    rw [h.first hy hz he hg hv,he,
      show speed Y 0 x = speed Z 0 x from (hv x hx).self_of_nhds]

theorem stable_coord (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbol.Stable (domain f S E) (Symbol.coord id A x l) := by
  intro w
  change Test f S (fun B => Symbol.coord id A x l B • w.val B)
  simpa only [Symbol.coord, id, Complex.coe_smul,reading] using
    Test.multiply (show Test f S w.val from w.property) A hx l

theorem vary_coord (h : Test f S F) {B : Surface}
    (hg : Good f S B) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ)
    {d : Surface} (hd : Regular S V d) :
    vary (fun C => reading A x l C • F C) B d =
      reading A x l B • vary F B d + l (d x) • F B := by
  have hc := ((reading_plot (Plot.line hg.regular hd 0) A hx l).smul
    (h.lineHas hg hd)).deriv
  simpa only [line_speed, line_zero,add_comm,vary] using hc
#print axioms reading_plot
#print axioms Test.multiply
#print axioms stable_coord
#print axioms vary_coord

end ADM.Slice
