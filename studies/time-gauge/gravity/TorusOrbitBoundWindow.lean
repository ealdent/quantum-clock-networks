import TorusOrbitBoundPath

/-! # One shrinking preparation window in operator norm -/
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

variable {ι : Type} {L : Filter ι} {b₀ : ι → ScaleTT.Frame}
  {v : ι → ↥neutral} {Y : ℝ → ℝ}

variable {X : ι → Detector} {εs : ι → ℝ}

theorem Barrier.initial_bound (p : Barrier T D C β ρ w F) (ht : 0 ≤ T)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℝ, ∀ (frame : ScaleTT.Frame) (A : Detector) (r : ℝ),
      (∀ z, |A.value z| ≤ 1) → (∀ z, |(F 0).value (frame.unit • z) * A.value z| ≤ r) →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 →
      |expect ((F 0).dilate frame.unit).act (A.act x)| ≤ 2*δ + r + Real.sqrt (frame.hbar*k) := by
  obtain ⟨R,B,h⟩ := p.trials δ hd
  have hh : |(0:ℝ)| ≤ T := by rwa [abs_zero]
  have hJ := B.zjet hh
  refine ⟨∑ i, (hJ.probe.symbol.grad i).cap ^ 2,?_⟩
  intro frame A r hA hr x hx
  have he := tower_residual (F:=(hJ.probe.dilate frame.positive.le).symbol)
    (G:=B.observation frame 0) (embed R) (fun _ => rfl)
    (first_dilate hJ.probe frame.positive.le)
  exact local_input (F:=((F 0).dilate frame.unit).toProbe)
    (G:=B.observation frame 0) (U:=A.toProbe) hA hr
    (fun z => h.close 0 hh (frame.unit • z)) he (x:=x.val) hx

theorem Barrier.image_energy (p : Barrier T D C β ρ w F) (ht : 0 ≤ T)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0)) (q : Windowing L b₀ (F 0) X εs)
    {x : ι → ↥neutral} (hx : ∀ᶠ j in L, ‖x j‖ ≤ 1) :
    Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act ((X j).act (x j))) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨k,hk⟩ := p.initial_bound ht (show 0 < r/4 by positivity)
  have hv : Tendsto (fun j => εs j + Real.sqrt ((b₀ j).hbar*k)) L (𝓝 0) := by
    simpa only [zero_mul,Real.sqrt_zero,add_zero] using q.shrink.add (hh.mul_const k).sqrt
  filter_upwards [q.bound,q.select,hx,hv.eventually
    (gt_mem_nhds (show 0 < r/2 by positivity))] with j hj hs hn hvj
  rw [Real.dist_eq,sub_zero]
  exact (hk (b₀ j) (X j) (εs j) hj hs (x j) hn).trans_lt
    (by change εs j + Real.sqrt ((b₀ j).hbar*k) < r/2 at hvj; linarith)

theorem Barrier.localized (p : Barrier T D C β ρ w F) (r : Reading T F U Y)
    (ht : 0 ≤ T) (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (q : Windowing L b₀ (F 0) X εs) :
    UniformZero L T (fun j t =>
      ‖(pull (b₀ j) ρ w t (U t) - (Y t:ℂ) • (1:End)) * (X j).act‖) := by
  let X₀ := UnitBall
  let J : Filter (ι × X₀) := L ×ˢ ⊤
  have hp : Tendsto (Prod.fst : ι × X₀ → ι) J L := tendsto_fst
  have hq : Windowing J (b₀ ∘ Prod.fst) (F 0) (X ∘ Prod.fst) (εs ∘ Prod.fst) :=
    ⟨hp.eventually q.bound,hp.eventually q.select,q.shrink.comp hp⟩
  have hi := p.image_energy (b₀:=b₀ ∘ Prod.fst) (L:=J) ht (hh.comp hp) hq
    (x:=fun i => i.2.val) (Eventually.of_forall fun i => i.2.property)
  have he := p.readout (L:=J) (v:=fun j => (X j.1).act j.2.val) (b₀:=b₀ ∘ Prod.fst) r ht (fun j => hb j.1) (hh.comp hp)
    ((hp.eventually q.contraction).mono fun j hj => hj j.2.val j.2.property) hi
  apply uniform_ball
  simp only [pull_error]
  exact he


#print axioms Barrier.localized
end ADM.Quantum.Osgood
