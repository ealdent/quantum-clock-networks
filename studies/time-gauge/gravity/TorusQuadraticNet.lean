import TorusQuadraticInstruments

/-! # A consistent dynamics on the algebraic union of mode observables. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

/-- A choice of support used only in the definition. -/
def region (P : instruments) := (mem_instruments.mp P.property).choose

theorem region_ok (P : instruments) :
    Supported (region P) P.val ∧ Supported (region P) (star P.val) :=
  (mem_instruments.mp P.property).choose_spec

abbrev Reading (a : ℝ) := {r : ℝ // |r| ≤ a}

variable (w : Window u a) (p q r : Reading a)

def evolveOp (P : instruments) : instruments :=
  ⟨transport s c (region P) p q P.val,
    mem_instruments.mpr ⟨region P,
      transport_supported w p.property q.property (region_ok P).1,
      by rw [←transport_star]
         exact transport_supported w p.property q.property (region_ok P).2⟩⟩

theorem evolveOp_apply {A : Finset Site} (P : instruments) (h : Supported A P.val) :
    (evolveOp w p q P).val = transport s c A p q P.val :=
  agree w (region_ok P).1 h p.property q.property

theorem evolveOp_support {A : Finset Site} (P : instruments) (h : Supported A P.val) :
    Supported A (evolveOp w p q P).val := by
  rw [evolveOp_apply w p q P h]
  exact transport_supported w p.property q.property h

theorem evolveOp_comp (P : instruments) :
    evolveOp w p q (evolveOp w q r P) = evolveOp w p r P := by
  apply Subtype.ext
  have h := (region_ok P).1
  rw [evolveOp_apply w p q _ (evolveOp_support w q r P h),evolveOp_apply w q r P h,
    evolveOp_apply w p r P h,transport_comp]

theorem evolveOp_self (P : instruments) : evolveOp w p p P = P := by
  apply Subtype.ext
  rw [evolveOp_apply w p p P (region_ok P).1,transport_self]
#print axioms region_ok
#print axioms evolveOp_apply
#print axioms evolveOp_support
#print axioms evolveOp_comp
#print axioms evolveOp_self

end ADM.Quantum.Osgood.Quadratic
