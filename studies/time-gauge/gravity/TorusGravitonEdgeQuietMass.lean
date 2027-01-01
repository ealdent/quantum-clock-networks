import TorusGravitonEdgeQuietEnergy

/-! # Concentration of the full raw Husimi law

The test can vary with the preparation and resolution. It need not be
invariant. The neighborhood of the origin is held fixed.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ}
  {y : Hilbert} {f : Labels → ℝ} {U : Set Labels}

/-- A quantitative bound for every raw test with a common small-value
neighborhood after scaling its labels by the square root of h. -/
theorem quiet_bound (w : Window u a) (ρ : TorusQuantum.Width) (hU : U ∈ 𝓝 (0 : Labels)) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ, Affordable h N →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ P : Probe AllMode, ∀ e : ℝ, 0 ≤ e →
      (∀ z, Real.sqrt h • z ∈ U → |P.value z| ≤ e) →
        |P.expect (travel β ρ w h x y t).val| ≤
          P.cap * C * h ^ ((571:ℝ)/640) + e := by
  obtain ⟨G,hG,hg⟩ := quiet_energy w ρ
  obtain ⟨d,hd,hd'⟩ := quiet_separation w ρ hU
  refine ⟨G / d,div_pos (zero_lt_one.trans_le hG) hd,?_⟩
  intro β hm h hh N hb y hy hmode x t hx ht P e he he'
  let B := Noise.meter (atPlanck β h) ρ w t
  let v := (travel β ρ w h x y t).val
  have hv : ‖v‖ ≤ 1 := (travel_unit β ρ w h x t hy).le
  have hn (z) : 0 ≤ B.value z := by
    unfold B
    rw [Noise.meter_value]
    exact vacuumEnergy_pos _
  have hp : 0 ≤ P.cap := (abs_nonneg _).trans (P.bounded 0)
  have h₁ := Law.readout (B.admissible hv) (P.admissible hv) hn hd he hp P.bounded
    (fun z hz => he' z (hd' β hm h hh t ht z hz))
  rw [Probe.mean _ hv,Probe.mean _ hv] at h₁
  refine h₁.trans ?_
  calc
    _ ≤ P.cap / d * (G * h ^ ((571:ℝ)/640)) + e :=
      add_le_add (mul_le_mul_of_nonneg_left
        (hg β hm h hh N hb y hy hmode x t hx ht) (div_nonneg hp hd.le)) le_rfl
    _ = _ := by ring

/-- Probability outside a fixed product neighborhood tends to zero at
the displayed rate. No translation symmetry of the event is needed. -/
theorem quiet_mass (w : Window u a) (ρ : TorusQuantum.Width) (hU : U ∈ 𝓝 (0 : Labels)) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ, Affordable h N →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ V : Set Labels, MeasurableSet V → Disjoint U V →
        |Packet.husimi (travel β ρ w h x y t) h (V.indicator (fun _ => (1:ℝ)))| ≤
          C * h ^ ((571:ℝ)/640) := by
  obtain ⟨C,hC,hc⟩ := quiet_bound w ρ hU
  refine ⟨C,hC,?_⟩
  intro β hm h hh N hb y hy hmode x t hx ht V hV hd
  let f := V.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hV
  have h₁ (z) : |f z| ≤ 1 := by
    by_cases hz : z ∈ V <;> simp [f,hz]
  let P : Probe AllMode := ⟨f,hf,1,h₁⟩
  let v := (travel β ρ w h x y t).val
  have hv : ‖v‖ ≤ 1 := (travel_unit β ρ w h x t hy).le
  have h₀ (z : Labels) (hz : Real.sqrt h • z ∈ U) :
      |(P.dilate (Real.sqrt h)).value z| ≤ 0 := by
    change |V.indicator (fun _ => (1:ℝ)) (Real.sqrt h • z)| ≤ 0
    rw [Set.indicator_of_notMem (Set.disjoint_left.mp hd hz),abs_zero]
  have H := hc β hm h hh N hb y hy hmode x t hx ht _ 0 le_rfl h₀
  rw [← Probe.mean _ hv,add_zero,show (P.dilate (Real.sqrt h)).cap = 1 from rfl,one_mul] at H
  exact H

theorem quiet_controls (w : Window u a) (ρ : TorusQuantum.Width)
    (hU : U ∈ 𝓝 (0 : Labels)) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ h : ℝ, 0 < h → ∀ N : ℕ, Affordable h N →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        Packet.Controls U h (C * h ^ ((571:ℝ)/640)) (travel β ρ w h x y t) := by
  obtain ⟨C,hC,hc⟩ := quiet_bound w ρ hU
  refine ⟨C,hC,?_⟩
  intro β hm h hh N hb y hy hmode x t hx ht f hf hp _ _ he
  let P : Probe AllMode := ⟨f,hf,1,hp⟩
  have H := hc β hm h hh N hb y hy hmode x t hx ht P 0 le_rfl
    (fun z hz => by change |f z| ≤ 0; rw [he z hz,abs_zero])
  rw [add_zero,show P.cap = 1 from rfl,one_mul] at H
  exact (le_abs_self _).trans H

#print axioms quiet_bound
#print axioms quiet_mass
#print axioms quiet_controls

end ADM.Quantum.Osgood.Pair.Edge
