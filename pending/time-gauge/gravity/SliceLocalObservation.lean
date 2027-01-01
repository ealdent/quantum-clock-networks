import SliceLocalEvent

/-! # Measurable bracket tests for event-dependent weights -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalWeight
open Pair
variable {ι : Type} [Fintype ι] {F : ι → Frame} {a : V} {i₀ : ι} {h δ : ℝ}
  {D : Accuracy.Device ι} {d : Finset (AtEvent F a)}

/-- Local generators with the tested device at one specified event.
The correction may be arbitrary subject to these action and domain laws. -/
structure Observation (F : ι → Frame) (a : V) (D : Accuracy.Device ι) (i₀ : ι) (h : ℝ) where
  weights : V → ι → Op D.H
  here : weights a = D.effect
  correction : V → Op D.H
  K : Module.End ℂ (Dom F i₀ D.H)
  L : Fin 3 → Module.End ℂ (Dom F i₀ D.H)
  acts : ∀ k, Acts F i₀ h weights correction k K (L k)

variable (O : Observation F a D i₀ h)

def Observation.Reads (d : Finset (AtEvent F a)) (δ : ℝ) : Prop :=
  ∀ T ∈ d, ∀ v : D.H, ‖v‖ = 1 →
    ‖residual T.val O.weights i₀ h O.K (O.L T.val.k) v‖ ≤ h^2 * δ

theorem Observation.fits_iff (hh : h ≠ 0) (hδ : 0 ≤ δ) :
    O.Reads d δ ↔ Accuracy.Fits (measurements d) D δ := by
  have aux (T : AtEvent F a) :
      (∀ v : D.H, ‖v‖ = 1 →
        ‖residual T.val O.weights i₀ h O.K (O.L T.val.k) v‖ ≤ h^2 * δ) ↔
      ‖Accuracy.action D.effect (Accuracy.raw T.val)‖ ≤ δ := by
    have ht : ∑ i, O.weights T.val.z.1 i = 1 := by rw [T.property,O.here,D.total]
    rw [residual_le_iff T.val (O.acts _) ht hh hδ,T.property,O.here]
  constructor
  · rintro hr _ ⟨T,hT,rfl⟩
    exact (aux T).mp (hr T hT)
  · intro hf T hT
    exact (aux T).mpr (hf _ ⟨T,hT,rfl⟩)

theorem Observation.exact_iff (hd : Covers d) (hh : h ≠ 0) :
    O.Reads d 0 ↔ ∀ i j, D.effect i * D.effect j ≠ 0 → Matches F a i j :=
  (O.fits_iff hh le_rfl).trans hd.exact_iff

/-- The list and constant are allowed to depend on the geometry and event
alone. No derivative bound on the weights or the correction is used. -/
theorem stable_at (F : ι → Frame) (a : V) :
    ∃ d : Finset (AtEvent F a), d.card ≤ Fintype.card ι * (Fintype.card ι - 1) ∧
      Covers d ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : Accuracy.Device ι) (i₀ : ι) (h : ℝ)
        (O : Observation F a D i₀ h), h ≠ 0 →
      (O.Reads d 0 ↔ ∀ i j, D.effect i * D.effect j ≠ 0 → Matches F a i j) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → O.Reads d (Accuracy.cost (Fintype.card ι - 1) t) →
        ∀ i j, ¬ Matches F a i j → ‖D.effect i * D.effect j‖ ≤ C*t := by
  obtain ⟨d,hc,hd⟩ := choose_event F a
  obtain ⟨C,hC,hb⟩ := hd.bound
  refine ⟨d,hc,hd,C,hC,?_⟩
  intro D i₀ h O hh
  refine ⟨O.exact_iff hd hh,?_⟩
  intro t ht ht' ho
  exact hb D t ht ht' ((O.fits_iff hh (pow_nonneg ht.le _)).mp ho)

#print axioms Observation.fits_iff
#print axioms Observation.exact_iff
#print axioms stable_at

end LocalWeight

end ADM.Slice
