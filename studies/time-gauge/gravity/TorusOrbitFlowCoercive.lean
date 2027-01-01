import TorusOrbitFlowUnsaturate

/-! # Entrywise estimates on clipped chart data imply finite raw orbit control -/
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

open TorusAtlas.Clip (Slots slots bound_hom bound_wave rawQ rawP encode qr sumLabel diffLabel
  sqLength pair single factor radial radial_ge identity_on)
open LatticeCharge (Site idx)
open LatticeAtlas (envelope envelope_pos)
open AntiWick.Infinite


def SlotError (K v : Slots) (f : ℝ) : Prop :=
  (∀ i, v.1 i ^ 2 ≤ K.1 i * f) ∧ (∀ i k, v.2 i k ^ 2 ≤ K.2 i k * f)

def slotChange (ha : 0 < a) (u : Slots) (x : Coord) : Slots :=
  slots (TorusAtlas.Clip.bound ha u) - slots x

/-- Weights may grow arbitrarily as the frequency increases. Position
and momentum have independent weights. The group element is common. -/
def ClippedControl (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (F : ℝ → Detector) (x p : ℝ → Coord) : Prop :=
  ∃ K N : Slots, ∀ t, |t| ≤ T → ∀ z : Labels, ∃ θ : I → ℝ,
    SlotError K (slotChange ha (rawQ β ρ 1 (shiftLabel θ z)) (x t)) ((F t).value z) ∧
    SlotError N (slotChange ha (rawP β ρ 1 (shiftLabel θ z)) (p t)) ((F t).value z)

theorem entry_tendsto {ι : Type*} {L : Filter ι} {f v : ι → ℝ} {K : ℝ}
    (h : Tendsto f L (𝓝 0)) (he : ∀ i, v i ^ 2 ≤ K * f i) :
    Tendsto v L (𝓝 0) := by
  have hh := (h.const_mul K).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh
  refine squeeze_zero_norm (fun i => ?_) hh
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (he i)

theorem slot_tendsto {ι : Type*} {L : Filter ι} {f : ι → ℝ} {v : ι → Slots} {K : Slots}
    (h : Tendsto f L (𝓝 0)) (he : ∀ i, SlotError K (v i) (f i)) :
    Tendsto v L (𝓝 0) := by
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact tendsto_pi_nhds.mpr fun g => entry_tendsto h (fun i => (he i).1 g)
  · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      entry_tendsto h (fun i => (he i).2 j k)

variable {x p : ℝ → Coord} {ha : 0 < a}

theorem ClippedControl.tube (h : ClippedControl T β ρ ha F x p)
    (hx : ∀ t, |t| ≤ T → ‖x t‖ ≤ a/4) (hp : ∀ t, |t| ≤ T → ‖p t‖ ≤ a/4)
    (hf : ∀ t, |t| ≤ T → ∀ z, 0 ≤ (F t).value z) :
    Tube T F (fun t => Packet.Chart.canonical β ρ (x t) (p t)) := by
  classical
  obtain ⟨K,N,he⟩ := h
  let Z := {t : ℝ // |t| ≤ T} × Labels
  let t (w : Z) := w.1.val
  let f (w : Z) := (F (t w)).value w.2
  let L : Filter Z := comap f (𝓝 0)
  have ht : Tendsto f L (𝓝 0) := tendsto_comap
  choose θ hq hm using fun j : Z => he (t j) j.1.property j.2
  let z (w : Z) := shiftLabel (θ w) w.2
  let A := fun j : Z => Packet.Chart.canonical β ρ (x (t j)) (p (t j))
  have hs : Tendsto (fun j => z j - A j) L (𝓝 0) :=
    unclipped_labels (x:=x ∘ t) (p:=p ∘ t) (z:=z) ha β ρ
      (fun j => hx _ j.1.property) (fun j => hp _ j.1.property)
      (slot_tendsto ht hq) (slot_tendsto ht hm)
  intro S r hr
  have he' : ∀ᶠ j in L, ∀ i ∈ S, dist (A j i) (z j i) < r := by
    refine (eventually_all_finset S).mpr fun i _ => ?_
    have h₁ : Tendsto (fun j => z j i - A j i) L (𝓝 0) :=
      ((continuous_apply i).tendsto 0).comp hs
    filter_upwards [h₁.eventually (Metric.ball_mem_nhds (0:ℂ) hr)] with j hj
    rw [dist_comm,dist_eq_norm]
    simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hj
  obtain ⟨U,hU,hu⟩ := Filter.mem_comap.mp he'
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ,hδ,fun r' h' y hy => ⟨θ (⟨r',h'⟩,y),?_⟩⟩
  have hm' : (F r').value y ∈ Metric.ball 0 δ := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (hf _ h' _)]
  exact hu (a:=(⟨r',h'⟩,y)) (hd hm')

#print axioms ClippedControl.tube
end ADM.Quantum.Osgood
