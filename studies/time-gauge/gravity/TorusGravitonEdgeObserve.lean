import TorusGravitonEdgePropagate
import TorusGravitonEdgeMeter

/-! # One joint observation of the full endpoint signature -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

/-- A common preparation. Its ray, number of modes and occupation bound
do not depend on either endpoint, the branch, the chart or the prior. -/
def input (N : ℕ) : Hilbert :=
  (exists_prepared sites initial N (fun i _ => initial_unit i)).choose

theorem prepared (N : ℕ) : Prepared sites initial N (input N) :=
  (exists_prepared sites initial N (fun i _ => initial_unit i)).choose_spec

theorem reading_error (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 → ∀ N, Affordable h N →
      ∀ x t, |x| ≤ a → |t| ≤ a → ∀ j : Channel,
        let v := travel β ρ w h x (input N) t
        ‖meter (depth N) j v - (signature (scale s c,x,t) j:ℂ) • v‖^2 ≤ C / ((N:ℝ)+1) := by
  obtain ⟨C,hC,hc⟩ := prepared_phase w ρ
  refine ⟨2*C,by positivity,?_⟩
  intro β hm h hh hs N hb x t hx ht j
  have hi : siteFreq (sensor j) ≤ 4 := by rw [sensor_freq]; exact tone_le _
  have hbound := hc β hm h hh hs hb (prepared N) (sensor j) (sensor_mem j) hi _ _
    (seed_ne j.2.1) (initial_sensor j) x t hx ht
  have hg : gain s c (sensor j) = tone j.1 * scale s c := by
    rw [gain,sensor_freq,scale,mul_comm]
  rw [phaseLoss,hg] at hbound
  have hz := phase_norm (mul_ne_zero (tone_pos j.1).ne' (scale_ne s u.branch))
    x t (seed_ne j.2.1)
  refine (meter_error (travel_unit β ρ w h x t (prepared N).unit) j _ hz).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

abbrev Record (N : ℕ) := ArrayMeter.Outcome Channel (N+1)

def reading (N : ℕ) (r : Record N) (j : Channel) : ℝ := Sample.raw (N+1) (r j)
def detector (N : ℕ) (r : Record N) := ArrayMeter.measurement (meter (depth N)) (N+1) r
def event (N : ℕ) (S : Finset (Record N)) := ArrayMeter.event (meter (depth N)) (N+1) S

theorem detector_povm (N : ℕ) :
    Sample.IsPOVM (fun k => detector N ((Fintype.equivFin (Record N)).symm k)) :=
  ArrayMeter.povm (meter_sa _) (meter_norm _) (meter_commute _) (N+1)

theorem event_eq (N : ℕ) (S : Finset (Record N)) : event N S = ∑ r ∈ S, detector N r := rfl

def Reject (N : ℕ) (p : Parameters) (η : ℝ) (S : Finset (Record N)) : Prop :=
  ∀ r, (∀ j, |reading N r j - signature p j| < η) → r ∉ S

/-- A quantitative bound before inversion. Arbitrarily correlated outputs
are allowed. For each N the joint readout has finitely many records. -/
theorem reading_bound (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 → ∀ N, Affordable h N →
      ∀ x t, |x| ≤ a → |t| ≤ a → ∀ η > 0, ∀ S, Reject N (scale s c,x,t) η S →
        Sample.ev (travel β ρ w h x (input N) t) (event N S) ≤
          (C / ((N:ℝ)+1)) / η^2 := by
  obtain ⟨C,hC,hc⟩ := reading_error w ρ
  refine ⟨24*C+24,by positivity,?_⟩
  intro β hm h hh hs N hb x t hx ht η he S hS
  refine (meter_bound (travel_unit β ρ w h x t (prepared N).unit)
    (Nat.succ_pos N) he (hc β hm h hh hs N hb x t hx ht) hS).trans_eq ?_
  rw [Nat.cast_add_one,← mul_div_assoc,← add_div]

#print axioms prepared
#print axioms reading_error
#print axioms detector_povm
#print axioms event_eq
#print axioms reading_bound

end ADM.Quantum.Osgood.Pair.Edge
