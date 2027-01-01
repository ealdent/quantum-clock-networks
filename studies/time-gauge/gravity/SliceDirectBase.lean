import SliceFamilyBase
import SliceCommonNull

/-! # Compactly parametrized normals on a common embedding patch -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

/-- Only the spatial spacetime frames need vary smoothly. The labeling by
the history coordinate need only be continuous into the compact band. -/
structure Bundle where
  F : ℝ → Frame
  K : Set ℝ
  p : ℝ → ℝ
  hp : Continuous p
  inside : ∀ r, p r ∈ K
  compact : IsCompact K
  opens : IsOpen (joint F)
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × Jet => (F q.1).n q.2) (joint F)

def Bundle.chart (b : Bundle) (r : ℝ) :=
  restrictFrame b.F b.opens b.compact (b.inside r)

abbrev Bundle.patch (b : Bundle) := b.chart 0

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}

theorem Bundle.same (b : Bundle) (r : ℝ) :
    domain (b.chart r) S ℂ = domain b.patch S ℂ := by
  ext z
  change Test (b.chart r) S z ↔ Test b.patch S z
  exact ⟨fun h => ⟨@h.smooth,@h.first⟩,fun h => ⟨@h.smooth,@h.first⟩⟩

theorem Bundle.move {b : Bundle} {r : ℝ} {V : Surface → Surface}
    (hu : Direction (b.chart r) S V) : Direction b.patch S V :=
  ⟨@hu.smooth,@hu.first⟩

/-- Joint smoothness is required only at parameters in the band and
at good surfaces. It uses an ambient extension in the band parameter. -/
structure Symbolic (b : Bundle) (S : Finset X) (T : ℝ → Surface → ℂ) : Prop where
  test : ∀ a ∈ b.K, Test b.patch S (T a)
  cont : ∀ A, ContinuousOn (fun a => T a A) b.K
  joint : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → Surface} {u : P → ℝ} {p : P},
    Plot S Y p → Good b.patch S (Y p) → u p ∈ b.K →
    (∀ᶠ w in 𝓝 p, ContDiffAt ℝ ∞ u w) →
    ContDiffAt ℝ ∞ (fun w => T (u w) (Y w)) p

theorem Symbolic.const (b : Bundle) (S : Finset X) (z : ℂ) :
    Symbolic b S (fun _ _ => z) where
  test _ _ := Test.const _ _ _
  cont _ := continuousOn_const
  joint _ _ _ _ := contDiffAt_const

theorem Symbolic.scale (ht : Symbolic b S T) (c : ℂ) :
    Symbolic b S (fun a A => c • T a A) where
  test a ha := (ht.test a ha).smul c
  cont A := continuousOn_const.smul (ht.cont A)
  joint hy hg hu hs := (ht.joint hy hg hu hs).const_smul c

theorem Symbolic.coordinate (ht : Symbolic b S T) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbolic b S (fun a R => reading A x l R • T a R) where
  test a ha := (ht.test a ha).multiply A hx l
  cont R := continuousOn_const.smul (ht.cont R)
  joint hy hg hu hs :=
    ((l.contDiff.contDiffAt.comp _ (hy.apply hx)).sub contDiffAt_const).smul (ht.joint hy hg hu hs)

theorem Symbolic.continuous (ht : Symbolic b S T) (A : Surface) :
    Continuous fun r => T (b.p r) A :=
  (ht.cont A).comp_continuous b.hp b.inside

theorem Symbolic.bounded (ht : Symbolic b S T) (A : Surface) :
    ∃ C : ℝ, ∀ r, ‖T (b.p r) A‖ ≤ C := by
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn (ht.cont A)
  exact ⟨C,fun r => hC _ (b.inside r)⟩
#print axioms Bundle.same
#print axioms Symbolic.const
#print axioms Symbolic.scale
#print axioms Symbolic.coordinate
#print axioms Symbolic.continuous
#print axioms Symbolic.bounded

end Direct

end ADM.Slice
