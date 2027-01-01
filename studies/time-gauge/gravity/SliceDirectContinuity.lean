import SliceDirectEinstein

/-! # Compact uniformity and norm continuity of metric entries -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}


theorem meter_continuous {P : Type*} [TopologicalSpace P] {K : Set ℝ}
    (hK : IsCompact K) (d : ℝ → ℝ) (hd : ∀ r, d r ∈ K)
    (f : ℝ × P → ℝ) (hf : Continuous f) (Y : P → ℝ →ᵇ ℂ)
    (he : ∀ p r, Y p r = (f (d r,p) : ℂ)) :
    Continuous (fun p => multiplier (Y p)) := by
  refine multiplier_isometry.continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let O := {z : ℝ × P | |f z - f (z.1,p)| < ε/2}
  have ho : IsOpen O := isOpen_lt
    (hf.sub (hf.comp (continuous_fst.prodMk continuous_const))).abs continuous_const
  have ho' : K ×ˢ ({p} : Set P) ⊆ O := by
    rintro ⟨a,p'⟩ ⟨_,hp'⟩
    have : p' = p := hp'
    simp [O,this,hε]
  obtain ⟨C,D,_,hD,hC,hp,h⟩ := generalized_tube_lemma hK isCompact_singleton ho ho'
  filter_upwards [hD.mem_nhds (hp (mem_singleton _))] with q hq
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro r
  rw [BoundedContinuousFunction.sub_apply,he,he,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  exact le_of_lt (show |f (d r,q) - f (d r,p)| < ε/2 from
    h (show (d r,q) ∈ C ×ˢ D from ⟨hC (hd _),hq⟩))

variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
open Family

theorem upper_continuous (i j : TiltIndex) :
    Continuous (fun p : V => Fiber.entry (upper b q hT p.2)
      (upper_bounds b q hT p.2) p.1 i j) := by
  apply meter_continuous (band_compact T) (index T) (index_mem hT)
    (fun z : ℝ × V => Dual.scalar (frames b q hT z.1) z.2 (tiltAxis i) (tiltAxis j))
    (((frames_scalar_smooth b q hT).continuous.clm_apply continuous_const).clm_apply continuous_const)
    (fun p => Fiber.symbol _ (upper_bounds b q hT p.2) p.1 i j)
  intro p r
  simp only [Fiber.symbol,realSymbol_apply,upper,commonFrame,
    restrict_scalar (frames_open b q hT) (band_compact T) (parameter hT r).property
      (common_covered b q hT (parameter hT r) (p.1,p.2))]
  rfl

theorem lower_continuous (i j : TiltIndex) :
    Continuous (fun p : V => Family.tensor b q hT p.1 p.2 i j) := by
  exact meter_continuous (band_compact T) (index T) (index_mem hT)
    (fun z : ℝ × V => (frames b q hT z.1).g z.2 (tiltAxis i) (tiltAxis j))
    (((frames_g_smooth b q hT).continuous.clm_apply continuous_const).clm_apply continuous_const)
    (fun p => Fiber.symbol _ (lower_bounds b q hT p.2) p.1 i j) (fun _ _ => rfl)

#print axioms meter_continuous
#print axioms upper_continuous
#print axioms lower_continuous

end Direct

end ADM.Slice
