import SliceDirectObservableBase

/-! Restriction and descent of Hilbert multipliers to the physical quotient. -/

noncomputable section
namespace ADM.Slice.Direct.Observable
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X} {B : Pair.Op Shift.H} (o : Observable b S B)
  {N M : X → ℝ} {V W : X → X}

def onFull : Module.End ℂ ↥(full b S) := pointAction B o.preserves

theorem onFull_apply (Ψ : ↥(full b S)) (A : Surface) :
    (o.onFull Ψ).val A = B (Ψ.val A) := rfl

theorem act_commute (L : ↥(bundleCore b S).algebra) :
    Commute o.onFull ((bundleCore b S).act L) := o.central L

theorem gen_commute (h : ℝ) (hn : Regular S ℝ N) (hv : Regular S X V) :
    Commute o.onFull (gen b h hn hv) := o.central (atParam b h hn hv)

theorem raised_commute (h : ℝ) (hn : Regular S ℝ N) (hv : Regular S X V)
    (hm : Regular S ℝ M) (hw : Regular S X W) :
    Commute o.onFull (raised b h hn hv hm hw) := o.central (rhs b h hn hv hm hw)

theorem solution {h : ℝ} {Ψ : ↥(full b S)} (hΨ : Solution h Ψ) : Solution h (o.onFull Ψ) := by
  intro N V hn hv
  have he := LinearMap.congr_fun (o.gen_commute h hn hv).symm.eq Ψ
  rw [Module.End.mul_apply,Module.End.mul_apply,hΨ hn hv,map_zero] at he
  exact he

def onSolutions (h : ℝ) : Module.End ℂ ↥(solutions b S h) where
  toFun Ψ := ⟨o.onFull Ψ.val,o.solution (Ψ := Ψ.val) Ψ.property⟩
  map_add' Ψ Φ := Subtype.ext (map_add o.onFull Ψ.val Φ.val)
  map_smul' c Ψ := Subtype.ext (map_smul o.onFull c Ψ.val)

theorem evaluate_action (h : ℝ) (A : Surface) (Ψ : ↥(solutions b S h)) :
    evaluate b S h A (o.onSolutions h Ψ) = B (evaluate b S h A Ψ) := rfl

theorem preserves_null (h : ℝ) (A : Surface) :
    LinearMap.ker (evaluate b S h A) ≤
      (LinearMap.ker (evaluate b S h A)).comap (o.onSolutions h) := by
  intro Ψ hΨ
  change evaluate b S h A Ψ = 0 at hΨ
  change evaluate b S h A (o.onSolutions h Ψ) = 0
  rw [o.evaluate_action,hΨ,map_zero]

private def quotientAction {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (F : Y →ₗ[ℂ] Shift.H)
    (L : Y →ₗ[ℂ] Y) (hL : LinearMap.ker F ≤ (LinearMap.ker F).comap L) :
    Module.End ℂ (Y ⧸ LinearMap.ker F) :=
  Submodule.mapQ _ _ L hL

/-- The action induced by the off-shell operator on the quotient itself. -/
def onPhysical (h : ℝ) (A : Surface) :=
  quotientAction (Y := ↥(solutions b S h)) (evaluate b S h A) (o.onSolutions h) (o.preserves_null h A)

theorem onPhysical_mk (h : ℝ) (A : Surface) (Ψ : ↥(solutions b S h)) :
    o.onPhysical h A (Submodule.Quotient.mk Ψ) = Submodule.Quotient.mk (o.onSolutions h Ψ) := rfl

/-- The evaluation equivalence exactly intertwines the descended action with
the original bounded operator. -/
theorem physical_action (h : ℝ) (A : Surface)
    (q : _) :
    physical b S h A (o.onPhysical h A q) = B (physical b S h A q) := by
  obtain ⟨Ψ,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact o.evaluate_action h A Ψ

#print axioms act_commute
#print axioms gen_commute
#print axioms raised_commute
#print axioms solution
#print axioms evaluate_action
#print axioms preserves_null
#print axioms onPhysical_mk
#print axioms physical_action

end ADM.Slice.Direct.Observable
