import TorusRicciPaths

/-! # Maximal proper duration between two homogeneous slices -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}


variable {γ : ℝ → State} {ε p : ℝ} {j : Fin 5} {r t : ℝ}

/-- Durations of causal tracks joining the indicated slices, allowed
to wind around the torus. The endpoints on each slice are free. -/
def durations (b : Gauge u) (γ : ℝ → State) (ε r t : ℝ) : Set ℝ :=
  {v | ∃ (α : ℝ → Event) (V : ℝ → Tangent),
    (α r).1 = r ∧ (α t).1 = t ∧
    (∀ y ∈ Icc r t, HasDerivAt α (V y) y) ∧
    ContinuousOn V (Icc r t) ∧
    (∀ y ∈ Icc r t, (α y).1 ∈ Ioo (-ε) ε) ∧
    (∀ y ∈ Icc r t, 0 < (V y).1) ∧
    (∀ y ∈ Icc r t, line b (γ (α y).1) (α y).2 (V y) (V y) ≤ 0) ∧
    v = ∫ y in r..t, speed b γ (α y) (V y)}

/-- The clock difference is an attained maximum over causal tracks.
Neither endpoints nor the spatial point used to read each slice need
to coincide. The maximizing example is a constant spatial position. -/
theorem maximum (h : Clock u j p ε γ) (b : Gauge u)
    (hr : r ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) (hrt : r < t) (x y : Point) :
    IsGreatest (durations b γ ε r t) (clockValue u (γ t) y - clockValue u (γ r) x) := by
  have aux (α : ℝ → Event) (h₁ : (α r).1 = r) (h₂ : (α t).1 = t) :
      timeField u γ (α t) - timeField u γ (α r) =
        clockValue u (γ t) y - clockValue u (γ r) x := by
    rw [timeField,timeField,h₁,h₂,clockValue_uniform (h.pure _ ht) (h.inside _ ht) _ y,
      clockValue_uniform (h.pure _ hr) (h.inside _ hr) _ x]
  constructor
  · let α : ℝ → Event := fun z => (z,x)
    let V : ℝ → Tangent := fun _ => (1,0)
    have hd (z) (_ : z ∈ Icc r t) : HasDerivAt α (V z) z :=
      (hasDerivAt_id' z).prodMk (hasDerivAt_const z x)
    have hi (z) (hz : z ∈ Icc r t) : (α z).1 ∈ Ioo (-ε) ε :=
      ⟨hr.1.trans_le hz.1,hz.2.trans_lt ht.2⟩
    have hf (z) (_ : z ∈ Icc r t) : 0 < (V z).1 := zero_lt_one
    have hc (z) (hz : z ∈ Icc r t) :
        line b (γ (α z).1) (α z).2 (V z) (V z) ≤ 0 := by
      have htr := timelike b (γ z) x
      rw [((h.pure z (hi z hz)).axisTime_eq (h.inside _ (hi z hz)) b x)] at htr
      exact htr.le
    refine ⟨α,V,rfl,rfl,hd,continuousOn_const,hi,hf,hc,?_⟩
    rw [← aux α rfl rfl]
    exact ((longest h b hrt α V hd continuousOn_const hi hf hc).2.mpr (fun _ _ => rfl)).symm
  · rintro v ⟨α,V,h₁,h₂,hd,hv,hi,hf,hc,rfl⟩
    rw [← aux α h₁ h₂]
    exact (longest h b hrt α V hd hv hi hf hc).1

#print axioms maximum
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
