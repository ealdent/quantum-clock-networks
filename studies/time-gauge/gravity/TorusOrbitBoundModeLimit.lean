import TorusOrbitBoundConvergence

/-! # Fixed-site stability under arbitrary simultaneous variation of the labels -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

variable {ι : Type} {l : Filter ι}
  {A₁ A₂ A₃ : ι → Differential} {v y : ι → Coord} {X P : ι → Slots}
  {S₁ : ι → Finset Site} {d₁ : ι → ChartState}

theorem dar_norm (L N : Differential) (x p : Coord)
    (hx : ‖x‖ ≤ B) (hp : ‖p‖ ≤ B) (hn : ‖N‖ ≤ J) :
    |dar L N x p| ≤ 2 * (‖L‖ * B) * (J * B) := by
  have ht (d : ChartState) (hd : ‖d‖ ≤ B) :
      |L d| ≤ ‖L‖ * B ∧ |N d| ≤ J * B := by
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)),
      (N.le_opNorm _).trans (mul_le_mul hn hd (norm_nonneg _) ((norm_nonneg N).trans hn))⟩
  have h₁ := ht (0,x,0) (by simpa [Prod.norm_def] using hx)
  have h₂ := ht (0,0,p) (by simpa [Prod.norm_def] using hp)
  exact dar_estimate h₁.1 h₂.1 h₁.2 h₂.2

theorem dar_difference (L M N : Differential) (x p : Coord) :
    dar L N x p - dar M N x p = dar (L-M) N x p := by
  simp only [dar,ContinuousLinearMap.sub_apply]
  ring

theorem dar_change (h : Tendsto (fun i => ‖A₁ i - A₂ i‖) l (𝓝 0))
    (hn : ∀ i, ‖A₃ i‖ ≤ J) (hv : ∀ i, ‖v i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) :
    Tendsto (fun i => dar (A₁ i) (A₃ i) (v i) (y i) - dar (A₂ i) (A₃ i) (v i) (y i))
      l (𝓝 0) := by
  have he := ((h.mul_const B).const_mul 2).mul_const (J*B)
  simp only [zero_mul,mul_zero] at he
  refine squeeze_zero_norm (fun i => ?_) he
  rw [Real.norm_eq_abs,dar_difference]
  exact dar_norm _ _ _ _ (hv i) (hy i) (hn i)

theorem shear_change (h : Tendsto (fun i => ‖A₁ i - A₂ i‖) l (𝓝 0))
    (hn : ∀ i, ‖A₃ i‖ ≤ J) (ha : 0 < a) (X P : ι → Slots) (g : Fin 5) :
    Tendsto (fun i => shearDar a (X i) (P i) (A₁ i) (A₃ i) g -
      shearDar a (X i) (P i) (A₂ i) (A₃ i) g) l (𝓝 0) := by
  obtain ⟨k,_,hk⟩ := clip_derivative_cap ha
  have hh : ClipBound a k := hk
  exact dar_change h hn (fun i => hh.shear (X i) g) (fun i => hh.shear (P i) g)

theorem wave_change (h : Tendsto (fun i => ‖A₁ i - A₂ i‖) l (𝓝 0))
    (hn : ∀ i, ‖A₃ i‖ ≤ J) (ha : 0 < a) (X P : ι → Slots) (j : Site) :
    Tendsto (fun i => waveDar a (X i) (P i) (A₁ i) (A₃ i) j -
      waveDar a (X i) (P i) (A₂ i) (A₃ i) j) l (𝓝 0) := by
  obtain ⟨k,_,hk⟩ := clip_derivative_cap ha
  have hh : ClipBound a k := hk
  simp only [waveDar,← Finset.sum_sub_distrib]
  refine sum_zero _ fun b _ => ?_
  exact dar_change h hn (fun i => hh.wave (X i) j b) (fun i => hh.wave (P i) j b)

#print axioms wave_change
end ADM.Quantum.Osgood
