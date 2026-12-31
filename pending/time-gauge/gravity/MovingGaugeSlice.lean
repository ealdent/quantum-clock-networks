import MovingGaugeProjection

/-! # A finite-dimensional translation factor in the measured space

The clock law is only almost sure separately for each group element.
The inverse formula is exact on original configurations. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {Ω G : Type} [MeasurableSpace Ω] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure Ω} {m : Measure G} {F : G → Ω → Ω} {q : Ω → G}

structure Translating (μ : Measure Ω) (F : G → Ω → Ω) (q : Ω → G) : Prop where
  zero : ∀ x, F 0 x = x
  add : ∀ s t x, F (s+t) x = F s (F t x)
  quasi : ∀ s, Measure.QuasiMeasurePreserving (F s) μ μ
  joint : Measurable (Function.uncurry F)
  read : Measurable q
  clock : ∀ s, ∀ᵐ x ∂μ, q (F s x) = s + q x

def basePoint (F : G → Ω → Ω) (q : Ω → G) (x : Ω) := F (-q x) x

def pack (F : G → Ω → Ω) (q : Ω → G) (x : Ω) := (q x,basePoint F q x)

namespace Translating

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem left (h : Translating μ F q) (x : Ω) :
    Function.uncurry F (pack F q x) = x := by
  change F (q x) (F (-q x) x) = x
  rw [← h.add,add_neg_cancel,h.zero]

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem action (h : Translating μ F q) (s : G) :
    ∀ᵐ x ∂μ, pack F q (F s x) = (s + q x,basePoint F q x) := by
  filter_upwards [h.clock s] with x hx
  simp only [pack,basePoint,hx,← h.add,neg_add_rev,add_assoc,neg_add_cancel,add_zero]

omit [MeasurableAdd₂ G] in
theorem base_measurable (h : Translating μ F q) : Measurable (basePoint F q) :=
  h.joint.comp (h.read.neg.prodMk measurable_id)

omit [MeasurableAdd₂ G] in
theorem pack_measurable (h : Translating μ F q) : Measurable (pack F q) :=
  h.read.prodMk h.base_measurable

variable [SFinite μ] [SFinite m] [m.IsAddRightInvariant]

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddRightInvariant] in
private theorem switch {P : G × Ω → Prop} (hp : MeasurableSet {y | P y}) :
    (∀ᵐ s ∂m, ∀ᵐ x ∂μ, P (s,x)) ↔ (∀ᵐ x ∂μ, ∀ᵐ s ∂m, P (s,x)) := by
  have hq : MeasurableSet {y : Ω × G | P (Prod.swap y)} := measurable_swap hp
  refine (Measure.ae_prod_iff_ae_ae (p:=P) hp).symm.trans ?_
  refine Iff.trans ?_ (Measure.ae_prod_iff_ae_ae (p:=fun y : Ω × G => P (Prod.swap y)) hq)
  exact ⟨fun h => Measure.measurePreserving_swap.quasiMeasurePreserving.ae h,
    fun h => Measure.measurePreserving_swap.quasiMeasurePreserving.ae h⟩

/-- Equality of null sets with the product of invariant measure and
the observed base marginal. No disintegration theorem is required. -/
theorem product (h : Translating μ F q) (hm : m ≠ 0)
    {P : G × Ω → Prop} (hp : MeasurableSet {z | P z}) :
    (∀ᵐ y ∂μ.map (pack F q), P y) ↔
      ∀ᵐ y ∂m.prod (μ.map (basePoint F q)), P y := by
  rw [ae_map_iff h.pack_measurable.aemeasurable hp,Measure.ae_prod_iff_ae_ae hp]
  have hh (s : G) : (∀ᵐ x ∂μ.map (basePoint F q), P (s,x)) ↔
      (∀ᵐ x ∂μ, P (s,basePoint F q x)) :=
    ae_map_iff h.base_measurable.aemeasurable ((measurable_const.prodMk measurable_id) hp)
  simp_rw [hh]
  let Q (y : G × Ω) := P (y.1,basePoint F q y.2)
  let R (y : G × Ω) := P (y.1 + q y.2,basePoint F q y.2)
  have hq : MeasurableSet {y | Q y} :=
    (measurable_fst.prodMk (h.base_measurable.comp measurable_snd)) hp
  have hr : MeasurableSet {y | R y} :=
    ((measurable_fst.add (h.read.comp measurable_snd)).prodMk
      (h.base_measurable.comp measurable_snd)) hp
  have he : (∀ᵐ s ∂m, ∀ᵐ x ∂μ, R (s,x)) ↔ (∀ᵐ s ∂m, ∀ᵐ x ∂μ, Q (s,x)) := by
    rw [switch hr,switch hq]
    constructor
    · intro hx
      filter_upwards [hx] with x hx'
      have h' := (measurePreserving_add_right m (-q x)).quasiMeasurePreserving.ae hx'
      simpa only [Q,R,add_assoc,neg_add_cancel,add_zero] using h'
    · intro hx
      filter_upwards [hx] with x hx'
      exact (measurePreserving_add_right m (q x)).quasiMeasurePreserving.ae hx'
  refine Iff.trans ?_ he
  constructor
  · intro hx
    exact Eventually.of_forall fun s => by
      filter_upwards [(h.quasi s).ae hx,h.action s] with x h₁ h₂
      rwa [h₂] at h₁
  · intro hs
    haveI : (ae m).NeBot := ae_neBot.mpr hm
    obtain ⟨s,h₁⟩ := hs.exists
    have hv : ∀ᵐ x ∂μ, P (pack F q (F s x)) := by
      filter_upwards [h₁,h.action s] with x hx he'
      rwa [he']
    have hw := (h.quasi (-s)).ae hv
    simpa only [← h.add,add_neg_cancel,h.zero] using hw

/-- With a measurable diagonal, the same unpacking inverts the measured
coordinates almost everywhere for the actual product law too. -/
theorem right (h : Translating μ F q) (hm : m ≠ 0)
    (hd : MeasurableSet {p : (G × Ω) × (G × Ω) | p.1 = p.2}) :
    ∀ᵐ y ∂m.prod (μ.map (basePoint F q)), pack F q (F y.1 y.2) = y := by
  have hh : MeasurableSet {p : G × Ω | pack F q (F p.1 p.2) = p} :=
    ((h.pack_measurable.comp h.joint).prodMk measurable_id) hd
  apply (h.product hm hh).mp
  rw [ae_map_iff h.pack_measurable.aemeasurable hh]
  exact Eventually.of_forall fun x => congrArg (pack F q) (h.left x)

end Translating

#print axioms Translating.left
#print axioms Translating.action
#print axioms Translating.product
#print axioms Translating.right
end ADM.MovingGauge
