import GowdySingleIntertwine
import GowdySingleFiniteRisk

/-! # A fixed finite set of accessed harmonics, without testing the spectators

Both each branch map and its effect commute with arbitrary spectator
unitaries and every independent mode rotation, on the whole product space.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

structure Supported (S : Finset ℕ) {A : Type} [Fintype A] (p : Instrument A fixed) where
  full : Instrument A Sector
  restrict : ∀ i (x : fixed), full.branch i x.val = (p.branch i x).val
  rotate_comm : ∀ α i x, rotate α (full.branch i x) = full.branch i (rotate α x)
  spectator : ∀ j ∉ S, ∀ W : Op H₂, ∀ i x,
    site Position₂.h j W (full.branch i x) = full.branch i (site Position₂.h j W x)

namespace Supported

variable {A : Type} [Fintype A] {p : Instrument A fixed} {S : Finset ℕ} (D : Supported S p)

theorem rotation (α : ℕ → ℝ) (i : A) (x : Sector) :
    rotate α (D.full.effect i x) = D.full.effect i (rotate α x) :=
  effect_through D.full _ (D.rotate_comm α) i x

theorem outside {j : ℕ} (hj : j ∉ S) (W : Op H₂) (i : A) (x : Sector) :
    site Position₂.h j W (D.full.effect i x) =
      D.full.effect i (site Position₂.h j W x) :=
  effect_through D.full _ (D.spectator j hj W) i x

theorem effect_restrict (i : A) (x : fixed) :
    D.full.effect i x.val = (p.effect i x).val := by
  have hm : D.full.effect i x.val ∈ fixed := by
    intro θ
    rw [shift,D.rotation]
    exact congrArg _ (x.property θ)
  let v : fixed := ⟨_,hm⟩
  suffices v = p.effect i x from congrArg Subtype.val this
  apply ext_inner_right ℂ
  intro y
  change ⟪D.full.effect i x.val,y.val⟫_ℂ = _
  rw [D.full.effect_inner,p.effect_inner,D.restrict,D.restrict]
  rfl

theorem probability (i : A) (x : fixed) :
    D.full.born x.val i = p.born x i := by
  rw [Instrument.born,Instrument.born,D.restrict]
  rfl

end Supported

namespace Design
variable {K : Set Point} (d : Design K)

def physicalSites (r : ℝ) (j : d.Setting) := ambient j.1.val j.2.val (d.c/r)

def supports (r : ℝ) (n : ℕ) : Supported d.sites (d.measure r n) where
  full := shots (trial (d.physicalSites r)) n
  restrict i x := (trials_through (d.tests r) (d.physicalSites r) fixed.subtypeL
    (fun j v => (ambient_fixed j.1.val j.2.val _ v).symm) n i x).symm
  rotate_comm α i x := trials_through (d.physicalSites r) (d.physicalSites r)
    (rotate α).toContinuousLinearEquiv.toContinuousLinearMap
    (fun j v => ambient_rotation j.1.val j.2.val _ α v) n i x
  spectator k hk W i x := trials_through (d.physicalSites r) (d.physicalSites r)
    (site Position₂.h k W).toContinuousLinearEquiv.toContinuousLinearMap
    (fun j v => ambient_other (j:=k) j.1.val j.2.val _
      (fun h => hk (h.symm ▸ j.1.property)) W v) n i x

def reader_support (hK : IsCompact K) (r : ℝ) :
    Supported d.sites (d.reader hK r).device :=
  d.supports r (lengthFor r)

end Design

#print axioms Supported.effect_restrict
#print axioms Supported.outside
#print axioms Design.reader_support

end ADM.Gowdy.Single
