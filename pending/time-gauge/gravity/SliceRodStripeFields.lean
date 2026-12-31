import SliceRodStripeBase

/-! # Equivariance and bounds at every phase label, without cutting down the wave sector -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Stripe (decode decode_mem)
open LatticeChart (shifted)
open AntiWick (turn)
open AntiWick.Infinite (component)
variable {us : Atlas s (-4*H)} (β ρ) (w : Window us a)

def Xfield (z : Labels) := weakX us (weaken (decode β ρ w z))
def Kfield (z : Labels) := weakK us (weaken (decode β ρ w z))

theorem Xfield_eq (z : Labels) : Xfield β ρ w z = pos (decode β ρ w z) :=
  weakX_eq (w.inside _ (decode_mem β ρ w z))

theorem Kfield_eq (z : Labels) : Kfield β ρ w z = mom (decode β ρ w z) :=
  weakK_eq (w.inside _ (decode_mem β ρ w z))

private theorem freeze_one {f : ℝ × Labels → TorusAtlas.State} (h : Continuous f) :
    Continuous (fun z : Labels => f (1,z)) :=
  h.comp (continuous_const.prodMk continuous_id)

private theorem decode_cont :
    Continuous (fun z => weaken (decode β ρ w z)) := by
  unfold decode
  exact freeze_one (Clip.data_cont β ρ w.pos s)

section
variable {f : TorusAtlas.State → R} (hf : ∀ d, Ball s us.t d → JointAt d f)
include hf w

private theorem cont_on (x : Point) :
    ContinuousOn (fun d => eval x (f d)) (compactSet s a) :=
  fun d hd => ((hf d (w.inside d (compact_subset s a hd)) x).continuousAt.comp
    (f:=fun y : TorusAtlas.State => (y,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

private theorem cont (x : Point) :
    Continuous (fun z => eval x (f (weaken (decode β ρ w z)))) :=
  (cont_on w hf x).comp_continuous
    (decode_cont β ρ w)
    (fun z => mem_compactSet (decode_mem β ρ w z))

private theorem bound (x : Point) :
    ∃ C : ℝ, ∀ z, |eval x (f (weaken (decode β ρ w z)))| ≤ C := by
  obtain ⟨C,hC⟩ := (Clip.compact s a).exists_bound_of_continuousOn (cont_on w hf x)
  exact ⟨C,fun z => (Real.norm_eq_abs _).ge.trans
    (hC _ (mem_compactSet (decode_mem β ρ w z)))⟩

private theorem cut_converges (x : Point) (z : Labels) :
    Tendsto (fun S : Finset Site => eval x (f (weaken (cutoff S (decode β ρ w z))))) atTop
      (𝓝 (eval x (f (weaken (decode β ρ w z))))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Clip.uniform_sections (cont_on w hf x) ε hε] with S hS
  exact hS _ (decode_mem β ρ w z)

private theorem equivariant
    (ht : ∀ (S : Finset Site) (j : I) (τ : ℝ) (z : Labels),
      f (weaken (cutoff S (decode β ρ w (turn (AntiWick.Infinite.component j) τ z)))) =
      translate (τ • axis j) (f (weaken (cutoff S (decode β ρ w z))))) :
    Equivariant (fun z => f (weaken (decode β ρ w z))) := by
  intro j τ z
  apply eval_ext
  intro x
  rw [eval_translate]
  refine tendsto_nhds_unique (cut_converges β ρ w hf x (turn (AntiWick.Infinite.component j) τ z))
    ((cut_converges β ρ w hf (x+τ • axis j) z).congr fun S => ?_)
  rw [ht,eval_translate]

end

theorem X_cont (x : Point) : Continuous (fun z => eval x (Xfield β ρ w z)) :=
  cont β ρ w (fun _ hd => jointX hd) x

theorem K_cont (x : Point) : Continuous (fun z => eval x (Kfield β ρ w z)) :=
  cont β ρ w (fun _ hd => jointK hd) x

theorem X_bound (x : Point) : ∃ C : ℝ, ∀ z, |eval x (Xfield β ρ w z)| ≤ C :=
  bound β ρ w (fun _ hd => jointX hd) x

theorem K_bound (x : Point) : ∃ C : ℝ, ∀ z, |eval x (Kfield β ρ w z)| ≤ C :=
  bound β ρ w (fun _ hd => jointK hd) x

private theorem both_shift (S : Finset Site) (j : I) (τ : ℝ) (z : Labels) :
    let y := decode β ρ w (turn (AntiWick.Infinite.component j) τ z)
    let d := decode β ρ w z
    us.X (cutoff S y) = LatticeChart.shifted (τ • axis j) (us.X (cutoff S d)) ∧
    us.K (cutoff S y) = LatticeChart.shifted (τ • axis j) (us.K (cutoff S d)) :=
  Clip.shift_coordinates (u:=us) (e:=project S (decode β ρ w z))
    (f:=project S (decode β ρ w (turn (AntiWick.Infinite.component j) τ z))) (τ • axis j)
    ((w.inside _ (decode_mem β ρ w _)).truncate S) ((w.inside _ (decode_mem β ρ w _)).truncate S)
    (Clip.turned (Osgood.unitFrame β) ρ w.pos S s j τ z)

private theorem diff_shift (v : Point) (A : Tensor R) :
    diagDiff (LatticeChart.shifted v A) = translate v (diagDiff A) := by
  rw [diagDiff,diagDiff,translate_sub]
  rfl

theorem X_turn : Equivariant (Xfield β ρ w) := by
  apply equivariant β ρ w (f:=weakX us) (fun _ hd => jointX hd)
  intro S j τ z
  exact (congrArg diagDiff (both_shift β ρ w S j τ z).1).trans (diff_shift _ _)

theorem K_turn : Equivariant (Kfield β ρ w) := by
  apply equivariant β ρ w (f:=weakK us) (fun _ hd => jointK hd)
  intro S j τ z
  exact (congrArg diagDiff (both_shift β ρ w S j τ z).2).trans (diff_shift _ _)

#print axioms X_cont
#print axioms K_bound
#print axioms X_turn
#print axioms K_turn
end ADM.Slice.Rod.StripeClock
