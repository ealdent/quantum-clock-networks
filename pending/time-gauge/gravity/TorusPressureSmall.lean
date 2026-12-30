import TorusPressureWave

/-! # For a fixed label every selected slot is eventually unsaturated -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem unit_limit {f : ℝ → ℝ} (hc : Continuous f) (hz : f 0 = 0) :
    ∀ᶠ m in 𝓝[>] (0:ℝ), factor (f m) = 1 := by
  have h : f 0 < 1/4 := by rw [hz]; norm_num
  filter_upwards [((hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
    (gt_mem_nhds h))] with m hm using inner (le_of_lt hm)

theorem factors_one (g : Fin 5) (j : Site) (f : ℝ → Slots)
    (hc : Continuous f) (hz : f 0 = 0) :
    ∀ᶠ m in 𝓝[>] (0:ℝ), hf a g (f m) = 1 ∧ wf a j (f m) = 1 := by
  unfold hf wf sqLength
  apply Filter.Eventually.and
  · apply unit_limit (f:=fun m => ((f m).1 g)^2/a^2)
    · fun_prop
    · simp [hz]
  · apply unit_limit (f:=fun m => (((f m).2 j 0)^2 + ((f m).2 j 1)^2)/a^2)
    · fun_prop
    · simp [hz]

theorem exact_slots (ha : 0 < a) (g : Fin 5) (j : Site) (z : Labels) :
    ∀ᶠ m in 𝓝[>] (0:ℝ),
    h (s:=s) b ρ ha g m z = m • Signal.hom g (Signal.shearQ ρ g) (Signal.shearP ρ g) z ∧
    w (s:=s) b ρ ha j m z = m • Signal.wave j (Signal.waveQ b j 0) (Signal.waveQ b j 1)
      (Signal.waveP b j 0) (Signal.waveP b j 1) z := by
  filter_upwards [factors_one (a:=a) g j (fun m => rawQ b ρ m z)
      ((rawQ_cont b ρ).comp (continuous_id.prodMk continuous_const)) (by ext <;> simp [rawQ]),
    factors_one (a:=a) g j (fun m => rawP b ρ m z)
      ((rawP_cont b ρ).comp (continuous_id.prodMk continuous_const)) (by ext <;> simp [rawP])]
    with m hm hn
  rw [shear_eq,wave_eq,hm.1,hn.1,hm.2,hn.2]
  simp only [one_mul]
  exact ⟨rfl,rfl⟩

#print axioms exact_slots

end ADM.Quantum.TorusAtlas.Clip.Pressure
