import GowdyArealSumUnitary

/-! # Continuous families of two-time evolutions on quantum log scale

The log scale is a genuine L² coordinate. The combined dynamics preserves
its probability density and generally acts nontrivially on translations
of that coordinate.
-/
noncomputable section
namespace ADM.Gowdy.ArealSum
open History MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000

structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  D : ℝ → Dynamics E
  joint : Continuous (fun z : ℝ × ℝ × ℝ × E => (D z.1).U z.2.1 z.2.2.1 z.2.2.2)

namespace Family
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Family E)

private theorem strong (s t : ℝ) (v : E) :
    Continuous (fun l => (F.D l).U s t v) :=
  F.joint.comp (continuous_id.prodMk (continuous_const.prodMk
    (continuous_const.prodMk continuous_const)))

private def evolve (s t : ℝ) : Op (Kin E) :=
  act (fun l => (F.D l).U s t) (F.strong s t)

private theorem evolve_ae (s t : ℝ) (x : Kin E) :
    ⇑(F.evolve s t x) =ᵐ[volume] fun l => (F.D l).U s t (x l) :=
  act_ae (fun l => (F.D l).U s t) (F.strong s t) x

private theorem evolve_joint :
    Continuous (fun z : ℝ × ℝ × Kin E => F.evolve z.1 z.2.1 z.2.2) := by
  have h (l : ℝ) (v : E) : Continuous (fun p : ℝ × ℝ => (F.D l).U p.1 p.2 v) :=
    (F.D l).joint.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have c := act_joint (fun p : ℝ × ℝ => fun l => (F.D l).U p.1 p.2)
    (fun p => F.strong p.1 p.2) h
  have e : Continuous (fun z : ℝ × ℝ × Kin E => ((z.1,z.2.1),z.2.2)) :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have k := c.comp e
  exact k

/-- Evolve all scale fibres without choosing a numerical scale. -/
def combine : Dynamics (Kin E) where
  U := F.evolve
  self s x := by
    apply Lp.ext
    filter_upwards [F.evolve_ae s s x] with l hl
    rw [hl,(F.D l).self]
  comp r s t x := by
    apply Lp.ext
    filter_upwards [F.evolve_ae s t (F.evolve r s x),F.evolve_ae r s x,F.evolve_ae r t x]
      with l hl hq hr
    rw [hl,hq,hr,(F.D l).comp]
  joint := F.evolve_joint

theorem combine_ae (s t : ℝ) (x : Kin E) :
    ⇑(F.combine.U s t x) =ᵐ[volume] fun l => (F.D l).U s t (x l) :=
  F.evolve_ae s t x

theorem norm_ae (s t : ℝ) (x : Kin E) :
    ∀ᵐ l ∂(volume : Measure ℝ), ‖F.combine.U s t x l‖ = ‖x l‖ := by
  filter_upwards [F.combine_ae s t x] with l hl
  rw [hl,LinearIsometryEquiv.norm_map]

/-- The Heisenberg translation compares propagators at distinct log scales. -/
theorem shift_ae (s t a : ℝ) (x : Kin E) :
    ⇑(F.combine.U t s (shift a (F.combine.U s t x))) =ᵐ[volume]
      fun l => (F.D l).U t s ((F.D (l-a)).U s t (x (l-a))) := by
  filter_upwards [F.combine_ae t s (shift a (F.combine.U s t x)),
    History.shift_ae a (F.combine.U s t x),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (F.combine_ae s t x)]
      with l hl hq hr
  rw [hl,hq,hr]

#print axioms Family
#print axioms combine
#print axioms combine_ae
#print axioms norm_ae
#print axioms shift_ae

end Family
end ADM.Gowdy.ArealSum
