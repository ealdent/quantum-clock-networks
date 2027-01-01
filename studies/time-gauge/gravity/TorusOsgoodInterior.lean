import TorusOsgoodRemoval

/-! # The true continuum Hamiltonian with an arbitrary exterior frozen -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


def Probe.interior {ι κ : Type} (F : Probe κ) (e : ι ↪ κ) (z : κ → ℂ) : Probe ι where
  value x := F.value (put e z x)
  cap := F.cap
  bounded _ := F.bounded _
  measurable := by
    apply F.measurable.comp
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ range e
    · obtain ⟨j,rfl⟩ := hi
      simp only [put_image]
      exact measurable_pi_apply _
    simp only [put_outside _ _ _ hi]
    exact measurable_const

theorem cutoff_limit {x : ChartState} (hx : x ∈ TorusAtlas.Clip.domain s a) :
    Tendsto (fun S => weaken (cutoff S x)) atTop (𝓝 (weaken x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [TorusAtlas.Clip.distance_zero s a he] with S hS
  exact hS x hx

variable (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
  (R : Finset Site) (t : ℝ) (z : AllMode → ℂ)

theorem fullPoint_slice :
    ∃ y : ChartState, fullPoint frame ρ w t ∘ put (embed R) z =
      fun x => y + sample frame ρ a R (frame.unit • x) := by
  let p := data frame ρ w.pos frame.unit (time s a (s+t))
  refine ⟨fullPoint frame ρ w t z - weaken (cutoff R (p z)) +
    ((time s a (s+t),0,0) : ChartState),?_⟩
  funext x
  have hv (y : AllMode → ℂ) :
      Tendsto (fun S => weaken (cutoff S (p y)) - weaken (cutoff R (p y))) atTop
        (𝓝 (fullPoint frame ρ w t y - weaken (cutoff R (p y)))) :=
    (cutoff_limit (TorusAtlas.Clip.data_mem frame ρ w.pos (time_mem w.pos s (s+t)) frame.unit y)).sub_const _
  have he := tendsto_nhds_unique (hv (put (embed R) z x))
    ((hv z).congr' ((eventually_ge_atTop R).mono fun S h => by
      dsimp only [p]
      rw [← map_sub,← map_sub,complement_data ρ w.pos (show R ⊆ S from h)]))
  have hx : weaken (cutoff R (p (put (embed R) z x))) =
      ((time s a (s+t),0,0) : ChartState) + sample frame ρ a R (frame.unit • x) := by
    dsimp only [p]
    rw [sample_base (β:=frame) rfl,put_comp]
  rw [Function.comp_apply,add_assoc,← hx]
  exact sub_eq_iff_eq_add.mp he

theorem clock_interior :
    BddTwo ((clockK frame ρ w t).toProbe.interior (embed R) z) := by
  obtain ⟨A,hA⟩ := sample_cap frame ρ w.pos R
  obtain ⟨B,hB⟩ := einstein_cap w
  obtain ⟨y,hy⟩ := fullPoint_slice frame ρ w R t z
  have he := (hA.comp (JetCap.dilate _ frame.positive.le)).shift y
  have hk : JetCap univ (fullPoint frame ρ w t ∘ put (embed R) z)
      (A*1+A*1*1) frame.unit := by rw [hy]; exact he
  exact JetCap.probe (F:=(clockK frame ρ w t).toProbe.interior (embed R) z)
    (hB.chain hk fun _ => fullPoint_mem frame ρ w t _)

#print axioms fullPoint_slice
#print axioms clock_interior
end ADM.Quantum.Osgood
