import DeSitterPhysicalPrepare

/-! # Exact unitary evolution on the zero-momentum Hilbert space -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable (e : Catalog) (c : ℝ)

theorem transfer_compose (M N : Step) (z : Weyl.Label) :
    Weyl.Label.transfer (comp M N) z =
      Weyl.Label.transfer M (Weyl.Label.transfer N z) := by
  simp [Weyl.Label.transfer,comp_top,comp_bot]

theorem inverse_covariant (s : ℝ) (i : ℕ) (z : Weyl.Label) (x : Space) :
    (prepare e c s).symm (Physical.Local i z x) =
      Physical.Local i (Weyl.Label.transfer (column e c s i).adj z)
        ((prepare e c s).symm x) := by
  apply (prepare e c s).injective
  rw [LinearIsometryEquiv.apply_symm_apply,prepare_covariant e c s,
    LinearIsometryEquiv.apply_symm_apply,← transfer_compose,right_inverse (column_det e c s i)]
  simp [Weyl.Label.transfer,ident,Step.top,Step.bot]

def evolve := Product.between (prepare e c)
def evolution := Product.between (onFixed e c)

theorem covariance (s t : ℝ) :
    Physical.Covariant (fun i => corrected c (k e i) s t) (evolve e c s t) := by
  intro i z x
  change prepare e c t ((prepare e c s).symm (Physical.Local i z x)) =
    Physical.Local i (Weyl.Label.transfer (transfer (frame 1 c (k e i) s) (frame 1 c (k e i) t)) z)
      (prepare e c t ((prepare e c s).symm x))
  rw [inverse_covariant,prepare_covariant e c t,transfer,transfer_compose,column_eq,column_eq]

theorem evolve_shift (s t : ℝ) (u : Point) (x : Space) :
    shift e u (evolve e c s t x) = evolve e c s t (shift e u x) :=
  Physical.covariant_rotate _ (fun _ => transform_det _ _ _ _ _) _ (covariance e c s t) _ x

theorem evolution_val (s t : ℝ) (x : fixed e) :
    (evolution e c s t x).val = evolve e c s t x.val := rfl

theorem identity (s : ℝ) (x : fixed e) : evolution e c s s x = x :=
  Product.between_self _ s x

theorem composition (s t v : ℝ) (x : fixed e) :
    evolution e c t v (evolution e c s t x) = evolution e c s v x :=
  Product.between_comp _ s t v x

theorem continuity :
    Continuous (fun z : ℝ × ℝ × ↥(fixed e) => evolution e c z.1 z.2.1 z.2.2) :=
  Product.between_joint (onFixed e c) (onFixed_continuous e c)

theorem transports (s t : ℝ) : evolution e c s t (state e c s) = state e c t := by
  change onFixed e c t ((onFixed e c s).symm (onFixed e c s (ground e))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Ambient Weyl covariance fixes the physical restriction up to one phase. -/
theorem unique_phase (s t : ℝ) {A : Op} {B : Unitary e}
    (ha : Physical.Covariant (fun i => corrected c (k e i) s t) A)
    (hb : ∀ x, (B x).val = A x.val) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, B x = z • evolution e c s t x := by
  obtain ⟨z,hz,h⟩ := Physical.unique_phase ha (covariance e c s t)
  exact ⟨z,hz,fun x => Subtype.ext ((hb x).trans (h x.val))⟩

#print axioms covariance
#print axioms evolve_shift
#print axioms evolution_val
#print axioms identity
#print axioms composition
#print axioms continuity
#print axioms transports
#print axioms unique_phase

end ADM.Quantum.HJ.Flow.DeSitter.Torus
