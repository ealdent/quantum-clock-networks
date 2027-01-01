import TorusGravitonTight

/-! # What finite local estimates suffice on an increasing band -/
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

/-- At numerical resolution n, require only finitely many matrix entry bounds. -/
def Fits (s c a : ℝ) (S : Finset Site) (n : ℕ) (ψ : ℝ → Hilbert) : Prop :=
  ∀ i ∈ S, ∀ t : ℝ, |t| ≤ a →
    ‖down i n (ψ t) - v (gain s c i) t • ψ t‖ ^ 2 ≤
      ‖v (gain s c i) t‖ ^ (2*n+2) + (1/(n:ℝ)^8)^2 / 2

theorem fit (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (S : Finset Site) (n : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Fits s c a S n (state β ρ w h) := by
  refine (eventually_all_finset S).mpr fun i _ => ?_
  rcases eq_or_ne n 0 with hn|hn
  · subst n
    simpa using down_limit w ρ hm i 0 1 zero_lt_one
  · let δ := (1/(n:ℝ)^8)^2 / 2
    have hp : 0 < 3*(n:ℝ) := by positivity
    filter_upwards [down_limit w ρ hm i n (δ/(3*n)) (by unfold δ; positivity)] with h hh t ht
    exact (hh t ht).trans_eq (by rw [mul_div_cancel₀ _ hp.ne'])

def Precise (s c a : ℝ) (S : Finset Site) (n : ℕ) (ψ : ℝ → Hilbert) : Prop :=
  ∀ i ∈ S, ∀ t : ℝ, |t| ≤ a →
    ‖down i n (ψ t) - v (gain s c i) t • ψ t‖ ≤ 1 / (n:ℝ)^8

theorem precision (hc : c ≠ 0) (s : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset Site, (∀ i ∈ S, (n:ℝ) ≤ siteFreq i) →
      ∀ ψ : ℝ → Hilbert, Fits s c a S n ψ → Precise s c a S n ψ := by
  obtain ⟨r,hr,hr',h⟩ := tight hc s ha
  have hp := tendsto_pow_const_mul_const_pow_of_abs_lt_one 16
    (show |r| < 1 by rwa [abs_of_nonneg hr])
  filter_upwards [h,hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_gt_atTop 0] with n hh hne hn S hS ψ hf i hi t ht
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : r^n ≤ (1/(n:ℝ)^8)^2 / 2 := by
    rw [div_pow,one_pow,← pow_mul,div_div,show 8*2 = (16:ℕ) by decide]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hne]
  have h2 : ‖v (gain s c i) t‖ ^ (2*n+2) ≤ r^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (hh i (hS i hi) t ht) _).trans
      (pow_le_pow_of_le_one hr hr'.le (by omega))
  refine le_of_sq_le_sq ((hf i hi t ht).trans ?_) (by positivity)
  linarith only [h1,h2]

#print axioms fit
#print axioms precision

end ADM.Quantum.Osgood.Pair
