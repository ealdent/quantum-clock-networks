import TorusCanonicalOverlayStep

/-! # One schedule shared by all signals and subsequent experiments -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

/-- One sequence for the whole input family. -/
structure Protocol (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (K : Set Fock.Space) where
  steps : ℝ → ℕ
  size : ℝ → ℕ
  cutoff : ℝ → ℕ
  grows : Tendsto steps (𝓝[>] (0:ℝ)) atTop
  order : ∀ᶠ h : ℝ in 𝓝[>] 0, steps h ≤ size h ∧ size h ≤ cutoff h ∧ cutoff h ≤ P.level h
  steady : ∀ᶠ h : ℝ in 𝓝[>] 0, L.Steady P K h (cutoff h) (size h) (steps h)
  clear : ∀ᶠ h : ℝ in 𝓝[>] 0, L.Clear P K h (size h) (steps h)
  light : Tendsto (fun h => h * displacement (size h)^2) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem protocol_exists (hc : c ≠ 0) (hK : IsCompact K) (price : ℕ → ℕ → ℕ → ℝ) :
    ∃ R : Protocol P L K,
      Tendsto (fun h => h * price (R.steps h) (R.size h) (R.cutoff h)) (𝓝[>] 0) (𝓝 0) := by
  choose m hm k hk hh using L.resolve_overlay P hc hK
  let cost (n : ℕ) := displacement (m n)^2 + |price n (m n) (k n)|
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs (n : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0, k n ≤ P.level h ∧
      (L.Steady P K h (k n) (m n) n ∧ L.Clear P K h (m n) n) ∧ h * cost n < 1/((n:ℝ)+1) :=
    (P.schedule.grows.eventually (eventually_ge_atTop (k n))).and ((hh n).and
      ((h0.mul_const (cost n)).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))))
  obtain ⟨n,hn,ho⟩ := Pair.Sequence.diagonal _ hs
  have hlow (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ cost i) :
      Tendsto (fun h => h * f (n h)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [ho,self_mem_nhdsWithin] with h h₁ hp
    have hpos : 0 < h := hp
    rw [abs_mul,abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left (hf _) hpos.le).trans h₁.2.2.le
  have hl := hlow (fun i => displacement (m i)^2) (by
    intro i
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (abs_nonneg _))
  exact ⟨⟨n,m ∘ n,k ∘ n,hn,ho.mono (fun h h₁ => ⟨hm _,hk _,h₁.1⟩),
    ho.mono (fun _ h₁ => h₁.2.1.1),ho.mono (fun _ h₁ => h₁.2.1.2),hl⟩,
    hlow (fun i => price i (m i) (k i)) (fun _ => le_add_of_nonneg_left (sq_nonneg _))⟩

#print axioms protocol_exists

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
