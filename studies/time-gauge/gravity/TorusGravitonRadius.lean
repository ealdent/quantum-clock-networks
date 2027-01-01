import TorusGravitonRapid

/-! # Uniform squeezing gap on the entire lattice -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

theorem v_continuous {p₀ : ℝ × ℝ} (hk : p₀.1 ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => v p.1 p.2) p₀ := by
  have hc : (p₀.1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine ContinuousAt.div ?_ ?_ (wave_den_ne _ _)
  · unfold waveNum q p waveH waveP waveAngle
    fun_prop (disch := assumption)
  · unfold waveDen q p waveH waveP waveAngle
    fun_prop (disch := assumption)

theorem uniform_radius (s : ℝ) (hc : c ≠ 0) (ha : 0 ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : Site, ∀ t, |t| ≤ a → ‖v (gain s c i) t‖ ≤ r := by
  obtain ⟨r,hr,hr',hh⟩ := tight hc s ha
  obtain ⟨m,hm,hm'⟩ := (hh.and (eventually_ge_atTop 1)).exists
  let K := Set.Icc (1:ℝ) m ×ˢ Set.Icc (-a) a
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have he : K.Nonempty :=
    ⟨(1,0),⟨le_rfl,by change (1:ℝ) ≤ m; exact_mod_cast hm'⟩,neg_nonpos.mpr ha,ha⟩
  let g (p : ℝ × ℝ) := ‖v (scale s c * p.1) p.2‖
  have hn (p : ℝ × ℝ) (hp : p ∈ K) : scale s c * p.1 ≠ 0 :=
    mul_ne_zero (scale_ne s hc) (zero_lt_one.trans_le hp.1.1).ne'
  have hg : ContinuousOn g K := by
    intro p hp
    let f (p : ℝ × ℝ) := (scale s c * p.1,p.2)
    have hf : ContinuousAt f p := by unfold f; fun_prop
    exact ((v_continuous (p₀:=f p) (hn p hp)).comp hf).norm.continuousWithinAt
  obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn he hg
  refine ⟨max r (g q),le_max_of_le_left hr,
    max_lt hr' ((v_squeeze (hn q hq)).inside q.2),fun i t ht => ?_⟩
  rcases le_total (m:ℝ) (siteFreq i) with h|h
  · exact le_max_of_le_left (hm i h t ht)
  · have h1 : 1 ≤ siteFreq i := TensorForm.K_ge_one _
    have h2 : (siteFreq i,t) ∈ K := ⟨⟨h1,h⟩,abs_le.mp ht⟩
    change g (siteFreq i,t) ≤ max r (g q)
    have h3 : g (siteFreq i,t) ≤ g q := hmax h2
    exact h3.trans (le_max_right _ _)

#print axioms v_continuous
#print axioms uniform_radius

end ADM.Quantum.Osgood.Pair
