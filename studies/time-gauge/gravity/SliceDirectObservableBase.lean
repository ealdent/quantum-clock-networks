import SliceDirectKernel

/-! Scalar multiplication on the bundle commutes with every descended field. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory
open scoped BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X} {B : Pair.Op Shift.H} {f : ℝ → ℂ}

/-- Apply a fixed Hilbert operator at every surface. -/
def pointAction (B : Pair.Op Shift.H)
    (hp : ∀ Ψ : ↥(full b S), (fun A => B (Ψ.val A)) ∈ full b S) :
    Module.End ℂ ↥(full b S) where
  toFun Ψ := ⟨fun A => B (Ψ.val A),hp Ψ⟩
  map_add' Ψ Φ := Subtype.ext (funext fun A => map_add B (Ψ.val A) (Φ.val A))
  map_smul' c Ψ := Subtype.ext (funext fun A => map_smul B c (Ψ.val A))

/-- Off-shell compatibility with the complete algebra of fields preserving
the core. No symmetry condition on the Hilbert operator is imposed. -/
structure Observable (b : Bundle) (S : Finset X) (B : Pair.Op Shift.H) : Prop where
  preserves : ∀ Ψ : ↥(full b S), (fun A => B (Ψ.val A)) ∈ full b S
  central : ∀ L : ↥(bundleCore b S).algebra,
    Commute (pointAction B preserves) ((bundleCore b S).act L)

/-- Assemble a new representative from the individual transformed packets.
The symbol need not map the chosen pointwise representatives literally into
the core, since null sets may depend on the input packet. -/
theorem packet_action (b : Bundle) (S : Finset X)
    (hB : ∀ ψ : Shift.H, ⇑(B ψ) =ᵐ[volume] fun r => f r * ψ r)
    (z : Sections b.patch S) (hz : z ∈ (bundleCore b S).D) :
    ∃ w : ↥(bundleCore b S).D, ∀ᵐ r ∂(volume : Measure ℝ), w.val r = f r • z r := by
  change z ∈ Submodule.span ℂ (atoms b S) at hz
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨T,ht,ψ,rfl⟩ := hz
    refine ⟨⟨ht.tensor (B ψ),ht.in_core (B ψ)⟩,?_⟩
    filter_upwards [hB ψ] with r hr
    rw [Symbolic.tensor,Symbolic.tensor,hr,smul_smul]
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards with r using (smul_zero (f r)).symm
  | add _ _ _ _ hv hw =>
    obtain ⟨v,hv⟩ := hv
    obtain ⟨w,hw⟩ := hw
    refine ⟨v+w,?_⟩
    filter_upwards [hv,hw] with r h₁ h₂
    rw [Submodule.coe_add,Pi.add_apply,Pi.add_apply,h₁,h₂,smul_add]
  | smul c _ _ hv =>
    obtain ⟨v,hv⟩ := hv
    refine ⟨c • v,?_⟩
    filter_upwards [hv] with r hr
    rw [Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.smul_apply,hr,smul_comm]

private theorem packet_rep (hB : ∀ ψ : Shift.H, ⇑(B ψ) =ᵐ[volume] fun r => f r * ψ r)
    (z w : ↥(bundleCore b S).D)
    (hw : ∀ᵐ r ∂(volume : Measure ℝ), w.val r = f r • z.val r) :
    ((bundleCore b S).rep w).val = fun A => B (((bundleCore b S).rep z).val A) := by
  refine funext fun A => Lp.ext ?_
  filter_upwards [(bundleCore b S).rep_ae w A,hB (((bundleCore b S).rep z).val A),
    (bundleCore b S).rep_ae z A,hw] with r hr hm hz he
  rw [hr,hm,hz,he]
  rfl

theorem observable_of_ae (b : Bundle) (S : Finset X)
    (hB : ∀ ψ : Shift.H, ⇑(B ψ) =ᵐ[volume] fun r => f r * ψ r) :
    Observable b S B := by
  let C := bundleCore b S
  have hp : ∀ Ψ : ↥(full b S), (fun A => B (Ψ.val A)) ∈ full b S := by
    intro Ψ
    obtain ⟨z,rfl⟩ := C.rep_surjective Ψ
    obtain ⟨w,hw⟩ := packet_action b S hB z.val z.property
    exact ⟨w,packet_rep hB z w hw⟩
  refine ⟨hp,fun L => LinearMap.ext fun Ψ => ?_⟩
  obtain ⟨z,rfl⟩ := C.rep_surjective Ψ
  obtain ⟨w,hw⟩ := packet_action b S hB z.val z.property
  have he : pointAction B hp (C.rep z) = C.rep w := Subtype.ext (packet_rep hB z w hw).symm
  change pointAction B hp (C.act L (C.rep z)) = C.act L (pointAction B hp (C.rep z))
  rw [he]
  refine Subtype.ext (funext fun A => Lp.ext ?_)
  change ⇑(B ((C.act L (C.rep z)).val A)) =ᵐ[volume] ⇑((C.act L (C.rep w)).val A)
  filter_upwards [hB ((C.act L (C.rep z)).val A),C.act_ae L z A,C.act_ae L w A,hw]
    with r hr hz hw' h
  rw [hr,hz,hw',h,map_smul]
  rfl

theorem observable_multiplier (b : Bundle) (S : Finset X) (f : ℝ →ᵇ ℂ) :
    Observable b S (Shift.multiplier f) :=
  observable_of_ae b S (Shift.multiplier_ae f)

/-- Includes sharp projections defined by indicators of measurable sets. -/
theorem observable_measurable (b : Bundle) (S : Finset X) (f : ℝ → ℂ)
    (hm : Measurable f) {c : ℝ} (hb : ∀ᵐ r ∂(volume : Measure ℝ), ‖f r‖ ≤ c) :
    Observable b S (ADM.Quantum.Sharp.multiply f hm hb) :=
  observable_of_ae b S (ADM.Quantum.Sharp.multiply_ae f hm hb)

#print axioms packet_action
#print axioms observable_of_ae
#print axioms observable_multiplier
#print axioms observable_measurable

end ADM.Slice.Direct
