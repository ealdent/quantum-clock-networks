import ModularTime.GowReturns

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

variable {u v : ℝ} {p q' : ℕ → ℝ} {j : ℕ → ℕ}

theorem go {m : ℕ} (top : Tendsto j atTop atTop) :
    Tendsto (fun n => j n+m) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right (j n) m) top

theorem leading (spec : Spectrum s t p) (top : Tendsto j atTop atTop)
    (r : Returns j (t-s)) (m : ℕ) :
    Tendsto (fun n => (p (j n+m)-1)/(tick (j n+m))^2) atTop
      (𝓝 (reading s t (sin (m*(t-s))))) := by
  refine carrier (c := cos (m*(t-s))) (small_tick.comp (go (m:=m) top))
    (fun n => tick_pos (j n+m)) (fun n => spec (j n+m)) ?_ ?_
  · change Tendsto (fun n => cs s t (tick (j n+m))) _ _
    simp only [cs_tick]
    exact (r.shift m).1
  · change Tendsto (fun n => sn s t (tick (j n+m))) _ _
    simp only [sn_tick]
    exact (r.shift m).2

theorem readings (a : Spectrum s t p) (b : Spectrum u v q')
    (same : Indistinguishable p q') (m : ℕ) :
    reading s t (sin (m*(t-s)))=reading u v (sin (m*(v-u))) := by
  obtain ⟨k,top,f,g⟩ := simultaneous (t-s) (v-u)
  have z := (leading a top f m).sub (leading b top g m)
  suffices reading s t (sin (m*(t-s)))-reading u v (sin (m*(v-u)))=0 from
    sub_eq_zero.mp this
  apply tendsto_nhds_unique z
  have ht := go (m:=m) top
  unfold Indistinguishable at same
  have h := (same.comp ht).mul ((small_tick.comp ht).pow 4)
  rw [zero_mul] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply]
  have w := tick_pos (k n+m)
  field_simp
  ring

theorem start (a : Spectrum s t p) (b : Spectrum u v q')
    (same : Indistinguishable p q') :
    (s⁻¹)^2-(t⁻¹)^2=(u⁻¹)^2-(v⁻¹)^2 := by
  have h := readings a b same 0
  simp [reading,c₂] at h
  simp only [inv_pow]
  linarith

theorem phase_eq (a : Spectrum s t p) (b : Spectrum u v q')
    (same : Indistinguishable p q') (m : ℕ) :
    (s⁻¹)^2*sin (m*(t-s))^2=(u⁻¹)^2*sin (m*(v-u))^2 := by
  have h := readings a b same m
  unfold reading c₂ at h
  linarith [start a b same]
end ModularTime.Gowdy

