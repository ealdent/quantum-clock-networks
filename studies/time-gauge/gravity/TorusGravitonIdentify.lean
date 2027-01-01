import TorusGravitonReliable

/-! # One observation recovers signed duration and the expansion parameter -/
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

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

open Sample (raw resolution resolution_pos)
variable {δ η b : ℝ} {K L : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

variable {B : Set Hilbert}

def report (K : Set (ℝ × ℝ)) (T h : ℝ) (p : Result h) :=
  Decode.read K T (outcome h p).1 (outcome h p).2

def errorSet (F : ℝ × ℝ → ℝ) (K : Set (ℝ × ℝ)) (T h t d ε : ℝ) :
    Finset (Result h) :=
  Finset.univ.filter (fun p => ε ≤ |F (report K T h p) - F (t,d)|)

/-- Each model may have its own small-h threshold. The apparatus depends only on
h. The table applied to the output depends only on the search region and T. -/
def Measures (w : Window u a) (ρ : TorusQuantum.Width) (B : Set Hilbert)
    (K L : Set (ℝ × ℝ)) (T : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ x ∈ B, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      (t,launchRate s c) ∈ L →
        ev (run β ρ w x h t) (effect h (errorSet F K T h t (launchRate s c) ε)) < δ

theorem identifies_on (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ x ∈ B, ‖x‖ = 1)
    (hK : IsCompact K) (hL : IsCompact L) (hL' : L ⊆ K)
    (hT : ∀ p ∈ L, |p.1| ≤ T) (hF : ContinuousOn F K)
    (hz : ∀ p ∈ K, ∀ q ∈ L, p.1 = 0 → q.1 = 0 → F p = F q) :
    Measures w ρ B K L T F := by
  intro ε δ hε hδ
  obtain ⟨η,hη,hcal⟩ := Decode.calibrate_on hK hL hL' hT hF hz
    (2*|launchRate s c|) hε
  filter_upwards [compact_joint w ρ hB hu hη hδ,
    level_limit.eventually (drift_uniform s u.branch a hη),
    level_limit.eventually (eventually_gt_atTop 0)] with h hh hd hn x hx β hm t ht hp
  refine hh x hx β hm t ht _ ?_
  intro p hy hz' hf
  exact (not_lt.mpr (Finset.mem_filter.mp hf).2)
    (hcal (t,launchRate s c) hp _ _ _ (phase_bound u.branch s t hn) (hd t ht) hy hz')

theorem identifies (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ x ∈ B, ‖x‖ = 1)
    (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (hF : ContinuousOn F K)
    (hz : ∀ p ∈ K, ∀ q ∈ K, p.1 = 0 → q.1 = 0 → F p = F q) :
    Measures w ρ B K K T F :=
  identifies_on w ρ hB hu hK hK Subset.rfl hT hF hz

theorem duration_and_rate (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ x ∈ B, ‖x‖ = 1)
    (hK : IsCompact K) (hT : ∀ p ∈ K, |p.1| ≤ T) (hd : ∀ p ∈ K, p.2 ≠ 0)
    (hb : 0 < b) :
    Measures w ρ B K K T Prod.fst ∧
    Measures w ρ B K K T (fun p => exp s * p.1 / p.2) ∧
    Measures w ρ B K {p ∈ K | b ≤ |p.1|} T Prod.snd := by
  refine ⟨identifies w ρ hB hu hK hT continuous_fst.continuousOn
    (fun _ _ _ _ h h' => h.trans h'.symm),?_,?_⟩
  · refine identifies w ρ hB hu hK hT
      ((continuous_const.mul continuous_fst).continuousOn.div continuous_snd.continuousOn hd) ?_
    intro p _ q _ hp hq
    simp [hp,hq]
  · refine identifies_on w ρ hB hu hK
      (hK.inter_right (isClosed_le continuous_const continuous_fst.abs)) inter_subset_left
      (fun p hp => hT p hp.1) continuous_snd.continuousOn ?_
    intro p _ q hq _ hz
    exact False.elim ((not_le.mpr hb) (by simpa [hz] using hq.2))

#print axioms identifies_on
#print axioms identifies
#print axioms duration_and_rate

end ADM.Quantum.Osgood.Pair
