import TorusOrbitBoundFock

/-! # Full Fock commutator with an arbitrary smooth measured block -/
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


theorem outerPoisson.strong (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (hg : BddTwo H) {S : ℕ → Finset Site}
    (hs : Tendsto S atTop atTop) (h : ∀ n, R ⊆ S n) (x : Fock AllMode) :
    Tendsto (fun n => (outerPoisson frame ρ w t (h n) hg).op x) atTop
      (𝓝 ((unrestricted frame ρ w t hg).op x)) := by
  obtain ⟨C,hC⟩ := contraction_cap frame ρ w hg
  let A := fun n => outerPoisson frame ρ w t (h n) hg
  let B := unrestricted frame ρ w t hg
  refine operator_strong (fun n => (A n).value) (fun n => (A n).measurable)
    (fun n => (A n).bounded) B.value B.measurable B.bounded
    (K:=C+C) (Eventually.of_forall fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => ?_) x
  · dsimp only [A]
    rw [outerPoisson.value]
    exact (abs_sub _ _).trans (add_le_add (hC _ _ (TorusAtlas.Clip.mem_compactSet
      (TorusAtlas.Clip.cutoff_mem _ (TorusAtlas.Clip.data_mem _ _ _ (time_mem w.pos s (s+t)) _ _))))
        (hC _ _ (fullPoint_mem frame ρ w t z)))
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hv := TorusAtlas.Clip.uniform_sections (contraction_cont frame ρ w hg (z ∘ embed R)) ε he
    filter_upwards [hs.eventually hv] with n hn
    dsimp only [A]
    rw [outerPoisson.value]
    exact hn _ (TorusAtlas.Clip.data_mem frame ρ w.pos (time_mem w.pos s (s+t)) frame.unit z)

theorem BoundedLimit.fock {A : ℕ → Detector} {B : Detector}
    (p : BoundedLimit A B) (x : Fock AllMode) :
    Tendsto (fun n => (A n).op x) atTop (𝓝 (B.op x)) := by
  obtain ⟨m,hm⟩ := p.bound
  exact operator_strong (fun n => (A n).value) (fun n => (A n).measurable)
    (fun n => (A n).bounded) B.value B.measurable B.bounded hm p.limit x

theorem unrestricted_commutator (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (R : Finset Site) :
    ∃ j : ℝ, 0 ≤ j ∧ ∀ (frame : ScaleTT.Frame), frame.width = β.width →
      ∀ (t k : ℝ), 0 ≤ k → ∀ {H : Probe (Mode R)} (hg : BddTwo H),
        (∀ z, secondCost Finset.univ hg.symbol z ≤ frame.hbar^2*k^2) →
        ‖bracket frame.hbar (clockK frame ρ w t).op (H.extend (embed R)).op -
          (unrestricted frame ρ w t hg).op‖ ≤ j*k*frame.hbar := by
  obtain ⟨j,hj,hK⟩ := generator_cost β ρ w R
  refine ⟨j,hj,?_⟩
  intro frame hb t k hk H hg hG
  obtain ⟨S,hs,h⟩ := exhaustion R
  exact outer_limit (F₀:=fun n => (clockPart frame ρ w (S n) t).op)
    (P₀:=fun n => (outerPoisson frame ρ w t (h n) hg).op)
    (clock_limit frame ρ w t hs).fock (outerPoisson.strong frame ρ w t hg hs h)
    (mul_nonneg (mul_nonneg hj hk) frame.hbar_pos.le)
    (Eventually.of_forall fun n => outerPoisson.error t (h n) hg hj hk
      (hK frame hb _ _ t) hG)

#print axioms unrestricted_commutator
end ADM.Quantum.Osgood
