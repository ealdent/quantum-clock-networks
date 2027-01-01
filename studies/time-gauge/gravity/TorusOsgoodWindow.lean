import TorusOsgoodInput
import TorusOsgoodCorrespondence

/-! # Uniformly small initial energy on the image of a shrinking localization -/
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


variable {F G U : ℝ → Detector} {α : ℝ → ℝ} {ι : Type} {L : Filter ι}
  {b₀ : ι → ScaleTT.Frame} {X : ι → Detector} {ε : ι → ℝ}

theorem Comparison.initial_bound (p : Comparison T D C β ρ w F G) (ht : 0 ≤ T)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℝ, ∀ (frame : ScaleTT.Frame) (A : Detector) (r : ℝ),
      (∀ z, |A.value z| ≤ 1) → (∀ z, |(F 0).value (frame.unit • z) * A.value z| ≤ r) →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 →
      |expect ((F 0).dilate frame.unit).act (A.act x)| ≤ 2*δ + r + Real.sqrt (frame.hbar*k) := by
  obtain ⟨B,V,R,M,h⟩ := p.cylinders δ hd
  have hh : |(0:ℝ)| ≤ T := by rwa [abs_zero]
  obtain ⟨J,hJ,hL,_⟩ := h.transport 0 hh
  refine ⟨∑ i, (hJ.probe.symbol.grad i).cap ^ 2,?_⟩
  intro frame A r hA hr x hx
  have he := tower_residual (F:=(hJ.probe.dilate frame.positive.le).symbol)
    (G:=((B 0).dilate frame.unit).toProbe) (embed R)
    (hL.dilate frame.unit) (first_dilate hJ.probe frame.positive.le)
  exact local_input (F:=((F 0).dilate frame.unit).toProbe)
    (G:=((B 0).dilate frame.unit).toProbe) (U:=A.toProbe) hA hr
    (fun z => h.value_error 0 hh (frame.unit • z)) he (x:=x.val) hx

/-- The amplitude may be any bounded invariant Borel selection. Neither smooth
edges nor a lower bound on the probability of selection is required. -/
structure Windowing (L : Filter ι) (b₀ : ι → ScaleTT.Frame)
    (F : Detector) (X : ι → Detector) (ε : ι → ℝ) : Prop where
  bound : ∀ᶠ j in L, ∀ z, |(X j).value z| ≤ 1
  select : ∀ᶠ j in L, ∀ z, |F.value ((b₀ j).unit • z) * (X j).value z| ≤ ε j
  shrink : Tendsto ε L (𝓝 0)

theorem Comparison.image_energy (p : Comparison T D C β ρ w F G) (ht : 0 ≤ T)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0)) (q : Windowing L b₀ (F 0) X ε)
    {x : ι → ↥neutral} (hx : ∀ᶠ j in L, ‖x j‖ ≤ 1) :
    Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act ((X j).act (x j))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨k,hk⟩ := p.initial_bound ht (show 0 < r/4 by positivity)
  have hv : Tendsto (fun j => ε j + Real.sqrt ((b₀ j).hbar*k)) L (𝓝 0) := by
    simpa only [zero_mul,Real.sqrt_zero,add_zero] using q.shrink.add (hh.mul_const k).sqrt
  filter_upwards [q.bound,q.select,hx,hv.eventually
    (gt_mem_nhds (show 0 < r/2 by positivity))] with j hj hs hn hvj
  rw [Real.dist_eq,sub_zero]
  exact (hk (b₀ j) (X j) (ε j) hj hs (x j) hn).trans_lt
    (by change ε j + Real.sqrt ((b₀ j).hbar*k) < r/2 at hvj; linarith)

#print axioms Comparison.initial_bound
#print axioms Comparison.image_energy
end ADM.Quantum.Osgood
