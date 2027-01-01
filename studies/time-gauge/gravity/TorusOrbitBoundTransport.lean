import TorusOrbitBoundModeLimit

/-! # Transport converges uniformly before quantization -/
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

theorem clipped_cut {Y : Type} [PseudoMetricSpace Y] {f : ChartState → Y}
    (hf : ContinuousOn f (compactSet s a)) (hs : Tendsto S₁ l atTop)
    (hd : ∀ j, d₁ j ∈ domain s a) :
    Tendsto (fun j => dist (f (weaken (cutoff (S₁ j) (d₁ j)))) (f (weaken (d₁ j))))
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.eventually (uniform_sections hf ε hε)] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hj _ (hd j)

theorem jet_cut (h : RegularError s a e) (hs : Tendsto S₁ l atTop)
    (hd : ∀ j, d₁ j ∈ domain s a) :
    Tendsto (fun j => ‖energyJet e (weaken (cutoff (S₁ j) (d₁ j))) -
      energyJet e (weaken (d₁ j))‖) l (𝓝 0) := by
  have hh := clipped_cut (f:=energyJet e) h.jet_continuous hs hd
  simpa only [dist_eq_norm] using hh

theorem growing_sum {γ : Type} {f g : ι → γ → ℝ} {S : ι → Finset γ}
    {m : γ → ℝ} (hs : Tendsto S l atTop) (hm : Summable m)
    (hf : ∀ j i, |f j i| ≤ m i) (hg : ∀ j i, |g j i| ≤ m i)
    (he : ∀ i, Tendsto (fun j => f j i - g j i) l (𝓝 0)) :
    Tendsto (fun j => (∑ i ∈ S j, f j i) - ∑' i, g j i) l (𝓝 0) := by
  classical
  let F := fun j i => if i ∈ S j then f j i else 0
  have hb (j i) : |F j i| ≤ m i := by
    unfold F
    split
    · apply hf
    simpa only [abs_zero] using ((abs_nonneg _).trans (hf j i))
  have hx (i : γ) : Tendsto (fun j => F j i - g j i) l (𝓝 0) := by
    refine (he i).congr' ?_
    filter_upwards [hs.eventually (eventually_ge_atTop ({i}:Finset γ))] with j hj
    unfold F
    rw [if_pos (Finset.singleton_subset_iff.mp hj)]
  have ht := dominated (f:=fun j i => F j i - g j i) (hm.add hm) hx
    (Eventually.of_forall fun j i => (abs_sub _ _).trans (add_le_add (hb j i) (hg j i)))
  refine ht.congr fun j => ?_
  have h1 : Summable (F j) := hm.of_norm_bounded (hb j)
  have h2 : Summable (g j) := hm.of_norm_bounded (hg j)
  rw [h1.tsum_sub h2,tsum_eq_sum (s:=S j) (fun i hi => show F j i = 0 from if_neg hi)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => if_pos hi

theorem dar_cut (w : Window u a) (h : RegularError s a e)
    (hs : Tendsto S₁ l atTop) (hd : ∀ j, d₁ j ∈ domain s a) (X P : ι → Slots) :
    Tendsto (fun j =>
      finiteDar a (X j) (P j) (energyJet e (weaken (cutoff (S₁ j) (d₁ j))))
        (clockJet u (d₁ j)) (S₁ j) -
      fullDar a (X j) (P j) (energyJet e (weaken (d₁ j))) (clockJet u (d₁ j))) l (𝓝 0) := by
  obtain ⟨N,_,hN⟩ := clockJet_cap w
  have hn (j) := hN _ (hd j)
  have hj := jet_cut h hs hd
  obtain ⟨m,hm,he⟩ := h.majorant w
  simp only [finiteDar,fullDar,add_sub_add_comm,← Finset.sum_sub_distrib]
  rw [← add_zero (0:ℝ)]
  refine Tendsto.add (sum_zero _ fun i _ => shear_change hj hn w.pos X P i) ?_
  exact growing_sum hs hm
    (fun j i => he _ (hd j) _ (mem_compactSet (cutoff_mem (S₁ j) (hd j))) (X j) (P j) i)
    (fun j i => he _ (hd j) _ (mem_compactSet (hd j)) (X j) (P j) i)
    (wave_change hj hn w.pos X P)

#print axioms dar_cut
end ADM.Quantum.Osgood
