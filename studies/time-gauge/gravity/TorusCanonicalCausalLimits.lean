import TorusCanonicalCausalDetection

/-! # A pulse-order question and its nonlinear Born law -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

variable {M : Measurement s c a} {N N' : ℝ → ℕ}

/-- One choice of the two offsets, both strengths, both centers and the
ancilla phase. The question can also be selected from a prior record. -/
structure Question (a : ℝ) where
  r : Reading a
  t : Reading a
  y : X
  z : X
  l : ℝ
  j : ℝ
  phase : ℂ
  unit : ‖phase‖ = 1

namespace Question

variable (Q : Question a)

def fits (C : ℝ) (Z : Set X) : Prop := Q.y ∈ Z ∧ Q.z ∈ Z ∧ |Q.l| ≤ C ∧ |Q.j| ≤ C

def predicted (p : Profile δ) (q : Profile σ) (b d : Slot) (s c : ℝ) : ℂ :=
  twist Q.l Q.j (signal p q b d s c Q.r Q.t Q.y Q.z)

def chance (p : Profile δ) (q : Profile σ) (b d : Slot) (s c : ℝ) (i : Fin 2) : ℝ :=
  let e := ‖Q.predicted p q b d s c - Q.phase‖^2/4
  if i = 1 then e else 1-e

def first (M : Measurement s c a) (n : ℕ) (p : Profile δ) (b : Slot)
    (h : ℝ) (β : ScaleTT.Frame) : End := M.fire n p b Q.y h β Q.r Q.l

def second (M : Measurement s c a) (n : ℕ) (q : Profile σ) (d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) : End := M.fire n q d Q.z h β Q.t Q.j

def experiment (M : Measurement s c a) (n m : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) : Fin 2 → End :=
  effect (Q.first M n p b h β) (Q.second M m q d h β) Q.phase

theorem probability {U V : End} {x : ↥neutral} (hx : ‖x‖ = 1)
    (H : Report U V (Q.predicted p q b d s c) x ε) (i : Fin 2) :
    |ev x (effect U V Q.phase i) - Q.chance p q b d s c i| < ε := by
  have he := H.interference hx Q.unit
  fin_cases i
  · have ht := congrArg (ev x) (H.povm Q.unit).total
    rw [Fin.sum_univ_two,map_add,Pair.Sample.ev_one,hx,one_pow] at ht
    change |ev x (effect U V Q.phase 0) - (1 - ‖Q.predicted p q b d s c - Q.phase‖^2/4)| < ε
    rw [abs_lt] at he ⊢
    constructor <;> linarith
  · exact he

/-- Convergence with arbitrary matched frame varying with h. -/
theorem limits (hp : M.Fires p b N) (hq : M.Fires q d N')
    {x : Fock.Space} (hx : ‖x‖ = 1)
    {β : ℝ → ScaleTT.Frame} (hm : ∀ h, Pair.Matched s (β h)) :
    let U := fun h => Q.first M (N h) p b h (β h)
    let V := fun h => Q.second M (N' h) q d h (β h)
    let ω := Q.predicted p q b d s c
    Tendsto (fun h => ‖(U h*V h) (M.state h x) - ω • (V h*U h) (M.state h x)‖)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ‖(U h*V h - V h*U h) (M.state h x)‖) (𝓝[>] 0) (𝓝 ‖ω-1‖) ∧
    (∀ i, Tendsto (fun h => ev (M.state h x) (Q.experiment M (N h) (N' h) p q b d h (β h) i))
      (𝓝[>] 0) (𝓝 (Q.chance p q b d s c i))) ∧
    (∀ {m : ℝ → ℕ} (F : (h : ℝ) → Fin (m h) → End), (∀ h, IsPOVM (F h)) →
      Tendsto (fun h => ∑ i, |ev ((U h*V h) (M.state h x)) (F h i) -
        ev ((V h*U h) (M.state h x)) (F h i)|) (𝓝[>] 0) (𝓝 0)) := by
  intro U V ω
  have hs (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, Report (U h) (V h) ω (M.state h x) ε := by
    filter_upwards [uniform hp hq (max |Q.l| |Q.j|) (isCompact_singleton (x:=Q.z) |>.insert Q.y)
      (isCompact_singleton (x:=x)) he] with h H
    exact H _ (hm h) x rfl Q.r Q.t Q.y (by simp) Q.z (by simp) Q.l Q.j
      (le_max_left _ _) (le_max_right _ _)
  have h1 (h : ℝ) : ‖M.state h x‖ = 1 := ((M.state h).norm_map x).trans hx
  refine ⟨_root_.Metric.tendsto_nhds.mpr fun ε he => ?_,
    _root_.Metric.tendsto_nhds.mpr fun ε he => ?_,
    fun i => _root_.Metric.tendsto_nhds.mpr fun ε he => ?_,
    fun {m} F hf => _root_.Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  · filter_upwards [hs ε he] with h H
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact H.gap
  · filter_upwards [hs ε he] with h H
    rw [Real.dist_eq]
    exact H.commutator (h1 h)
  · filter_upwards [hs ε he] with h H
    rw [Real.dist_eq]
    exact Q.probability (h1 h) H i
  · filter_upwards [hs (ε/2) (half_pos he)] with h H
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact (H.ordinary (h1 h) (hf h)).trans_eq (by ring)

end Question

#print axioms Question.probability
#print axioms Question.limits

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
