import TorusOsgoodTransport

/-! # Spectral removal for the classical bracket, before any operator limit -/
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


theorem exhaustion (R : Finset Site) :
    ∃ S : ℕ → Finset Site, Tendsto S atTop atTop ∧ ∀ n, R ⊆ S n := by
  obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  exact ⟨fun n => R ∪ s n, tendsto_atTop_mono (f:=s)
    (fun _ => Finset.subset_union_right) hs,fun _ => Finset.subset_union_left⟩

variable {B : Detector} {G : Probe (Mode R)}
  (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
  (t : ℝ) (hg : BddTwo G) (hl : B.Lifts (embed R) G)

theorem bracket_converges {S : ℕ → Finset Site} (hs : Tendsto S atTop atTop)
    (h : ∀ n, R ⊆ S n) (z : AllMode → ℂ) :
    Tendsto (fun n => (bracketPart frame ρ w t (h n) hg hl).value z)
      atTop (𝓝 (fullBracket frame ρ w t hg z)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hv := TorusAtlas.Clip.uniform_sections (contraction_cont frame ρ w hg (z ∘ embed R)) ε he
  filter_upwards [hs.eventually hv] with n hn
  rw [bracketPart_contraction]
  exact hn _ (TorusAtlas.Clip.data_mem frame ρ w.pos (time_mem w.pos s (s+t)) frame.unit z)

def clockBracket (hg : BddTwo G) (hl : B.Lifts (embed R) G) : Detector where
  value := fullBracket frame ρ w t hg
  cap := (contraction_cap frame ρ w hg).choose
  bounded z := (contraction_cap frame ρ w hg).choose_spec _ _ (fullPoint_mem frame ρ w t z)
  measurable := by
    obtain ⟨S,hs,h⟩ := exhaustion R
    exact measurable_of_tendsto_metrizable
      (fun n => (bracketPart frame ρ w t (h n) hg hl).measurable)
      (tendsto_pi_nhds.mpr (bracket_converges frame ρ w t hg hl hs h))
  invariant := by
    obtain ⟨S,hs,h⟩ := exhaustion R
    intro i r z
    apply tendsto_nhds_unique (bracket_converges frame ρ w t hg hl hs h _)
    exact (bracket_converges frame ρ w t hg hl hs h z).congr' (Eventually.of_forall
      fun n => ((bracketPart frame ρ w t (h n) hg hl).invariant i r z).symm)

theorem bracket_limit {S : ℕ → Finset Site} (hs : Tendsto S atTop atTop)
    (h : ∀ n, R ⊆ S n) :
    BoundedLimit (fun n => bracketPart frame ρ w t (h n) hg hl)
      (clockBracket frame ρ w t hg hl) := by
  obtain ⟨C,hC⟩ := contraction_cap frame ρ w hg
  refine ⟨⟨C+C,Eventually.of_forall fun n => ae_of_all _ fun z => ?_⟩,
    ae_of_all _ (bracket_converges frame ρ w t hg hl hs h)⟩
  rw [bracketPart_contraction]
  exact (abs_sub _ _).trans (add_le_add (hC _ _ (TorusAtlas.Clip.mem_compactSet
    (TorusAtlas.Clip.cutoff_mem _ (TorusAtlas.Clip.data_mem _ _ _ (time_mem w.pos s (s+t)) _ _))))
      (hC _ _ (fullPoint_mem frame ρ w t z)))

#print axioms bracket_converges
#print axioms bracket_limit
end ADM.Quantum.Osgood
