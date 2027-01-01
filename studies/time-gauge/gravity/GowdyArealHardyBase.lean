import GowdyArealEnergyEncode
import GowdyArealFourier
import GowdyArealWindow

/-! # Time events in a positive-energy channel

A sharp time event acts on the full energy line by Fourier conjugation.
Its compression to positive energies has both input and output projected.
The negative part here uses the strictly negative half-line. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pos : Kin E →L[ℂ] Kin E := event (measurableSet_Ioi (a := (0 : ℝ)))

def neg : Kin E →L[ℂ] Kin E := event (measurableSet_Iio (a := (0 : ℝ)))

theorem pos_positive (x : Kin E) : Positive (pos x) := by
  unfold pos
  filter_upwards [event_ae measurableSet_Ioi x] with k hk
  intro h
  rw [hk,indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr h))]

theorem pos_eq {x : Kin E} (hx : Positive x) : pos x = x := by
  unfold pos
  apply Lp.ext
  filter_upwards [event_ae measurableSet_Ioi x,hx] with k hk h
  rw [hk]
  by_cases hp : 0 < k
  · rw [indicator_of_mem (mem_Ioi.mpr hp)]
  rw [indicator_of_notMem (mt mem_Ioi.mp hp),h (le_of_not_gt hp)]

theorem pos_inner (x y : Kin E) : ⟪pos x,y⟫_ℂ = ⟪x,pos y⟫_ℂ :=
  event_inner _ x y

theorem neg_inner (x y : Kin E) : ⟪neg x,y⟫_ℂ = ⟪x,neg y⟫_ℂ :=
  event_inner _ x y

theorem pos_add_neg (x : Kin E) : pos x + neg x = x := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  unfold pos neg
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (event measurableSet_Ioi x) (event measurableSet_Iio x),
    event_ae measurableSet_Ioi x,event_ae measurableSet_Iio x,hne] with k h hp hn hk
  rw [h,Pi.add_apply,hp,hn]
  rcases lt_or_gt_of_ne hk with h | h
  · simp [h,not_lt.mpr h.le]
  simp [h,not_lt.mpr h.le]

theorem positive_iff_neg_eq_zero (x : Kin E) : Positive x ↔ neg x = 0 := by
  constructor
  · intro hx
    exact add_left_cancel (calc
      pos x + neg x = x := pos_add_neg x
      _ = pos x + 0 := by rw [pos_eq hx,add_zero])
  · intro hx
    have h := pos_add_neg x
    rw [hx,add_zero] at h
    exact h ▸ pos_positive x

theorem pos_neg_sq (x : Kin E) : ‖pos x‖^2 + ‖neg x‖^2 = ‖x‖^2 := by
  rw [pos,neg,event_norm_sq,event_norm_sq,← integral_norm_sq]
  have h := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (integrable_norm_sq x)
  rwa [compl_Ioi,integral_Iic_eq_integral_Iio] at h

variable [CompleteSpace E] {S : Set ℝ}

/-- Sharp time event on the dilation space, expressed in energy coordinates. -/
def read (hS : MeasurableSet S) : Kin E →L[ℂ] Kin E :=
  fourier.toLinearIsometry.toContinuousLinearMap.comp
    ((event hS).comp fourier.symm.toLinearIsometry.toContinuousLinearMap)

theorem read_apply (hS : MeasurableSet S) (x : Kin E) :
    read hS x = fourier (event hS (fourier.symm x)) := rfl

theorem read_le (hS : MeasurableSet S) (x : Kin E) : ‖read hS x‖ ≤ ‖x‖ := by
  rw [read_apply,LinearIsometryEquiv.norm_map]
  exact (event_le hS _).trans_eq (fourier.symm.norm_map x)

theorem read_idem (hS : MeasurableSet S) (x : Kin E) : read hS (read hS x) = read hS x := by
  rw [read_apply,read_apply,LinearIsometryEquiv.symm_apply_apply,event_idem]

theorem read_coefficient (hS : MeasurableSet S) (x y : Kin E) :
    ⟪x,read hS y⟫_ℂ = ∫ q in S, ⟪fourier.symm x q,fourier.symm y q⟫_ℂ := by
  rw [← fourier.symm.inner_map_map x (read hS y),read_apply,
    LinearIsometryEquiv.symm_apply_apply,event_coefficient]

theorem read_inner (hS : MeasurableSet S) (x y : Kin E) :
    ⟪read hS x,y⟫_ℂ = ⟪x,read hS y⟫_ℂ := by
  rw [← fourier.symm.inner_map_map (read hS x) y,
    ← fourier.symm.inner_map_map x (read hS y),read_apply,read_apply,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,event_inner]

/-- Positive-energy compression of the time event. -/
def compress (hS : MeasurableSet S) : Kin E →L[ℂ] Kin E :=
  pos.comp ((read hS).comp pos)

theorem compress_apply (hS : MeasurableSet S) {x : Kin E} (hx : Positive x) :
    compress hS x = pos (read hS x) := by
  change pos (read hS (pos x)) = _
  rw [pos_eq hx]

theorem compress_positive (hS : MeasurableSet S) (x : Kin E) : Positive (compress hS x) :=
  pos_positive (read hS (pos x))

theorem compress_inner (hS : MeasurableSet S) (x y : Kin E) :
    ⟪compress hS x,y⟫_ℂ = ⟪x,compress hS y⟫_ℂ := by
  change ⟪pos (read hS (pos x)),y⟫_ℂ = ⟪x,pos (read hS (pos y))⟫_ℂ
  rw [pos_inner,read_inner,pos_inner]

#print axioms pos
#print axioms neg
#print axioms pos_positive
#print axioms pos_eq
#print axioms pos_inner
#print axioms neg_inner
#print axioms pos_add_neg
#print axioms positive_iff_neg_eq_zero
#print axioms pos_neg_sq
#print axioms read
#print axioms read_apply
#print axioms read_le
#print axioms read_idem
#print axioms read_coefficient
#print axioms read_inner
#print axioms compress
#print axioms compress_apply
#print axioms compress_positive
#print axioms compress_inner

end ADM.Gowdy.ArealHardy
