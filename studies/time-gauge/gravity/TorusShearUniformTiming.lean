import TorusShearUniformGrid

/-! # Timing a query with calibration shots at the same unknown kick -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 290000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}
open Trials
variable {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {τ e : ℝ}

/-- The closest measured reference works without knowing the orientation
or magnitude, because the lower and upper rates use the very same rise. -/
private theorem nearest {P : ℝ → ℝ} {f : Tag T τ → ℝ} {m : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (ht : |t| ≤ T) (hm : 0 < m)
    (hP : ∀ y, |y| ≤ T → |P y - P t| ∈ Icc (m*|y-t|/4) (3*m*|y-t|/4))
    (hf : ∀ i, |f i - P (duration T τ t i)| < m*τ/32) :
    |reference T τ (closest T τ f) - t| < τ := by
  obtain ⟨i,hi⟩ := reference_near hτ ht
  let k := closest T τ f
  have h₁ : |f none - P t| < m*τ/32 := hf none
  have h₂ : |f (some i) - P (reference T τ i)| < m*τ/32 := hf (some i)
  have h₃ : |f (some k) - P (reference T τ k)| < m*τ/32 := hf (some k)
  have h₄ := (hP (reference T τ i) (reference_bound hT hτ i)).2
  have h₅ := (hP (reference T τ k) (reference_bound hT hτ k)).1
  have h₆ : |f (some k) - f none| ≤ |f (some i) - f none| := closest_bound T τ f i
  have h₇ : |f (some i) - f none| < m*τ/8 := by
    rw [abs_sub_comm (f none)] at h₁
    linarith only [h₁,h₂,h₄,mul_lt_mul_of_pos_left hi hm,
      abs_sub_le (f (some i)) (P (reference T τ i)) (f none),
      abs_sub_le (P (reference T τ i)) (P t) (f none)]
  rw [abs_sub_comm (f (some k))] at h₃
  apply (mul_lt_mul_iff_right₀ hm).mp
  change m * |reference T τ k - t| < m * τ
  linarith only [h₁,h₃,h₅,h₆,h₇,mul_pos hm hτ,
    abs_sub_le (P (reference T τ k)) (f (some k)) (P t),
    abs_sub_le (f (some k)) (f none) (P t)]

theorem Calibrated.time_error (q : Calibrated u a j Γ b d T δ D X)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hδ : δ ≤ v*τ/64)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T) {f : Tag T τ → ℝ}
    (hf : ∀ i, |f i - coherent (D (duration T τ t i)) j (X p)| < v*τ/64) :
    |reference T τ (closest T τ f) - t| < τ := by
  let P := fun y => 1/2 - dial u a j Γ p y/4
  have hT := (r.rays p hp).duration
  have hr := r.lower p hl hp
  refine nearest (P:=P) hT hτ ht (r.speed.trans_le hr) ?_ ?_
  · intro y hy
    have H := r.ticks p hl hp y t hy ht
    unfold P
    rw [sub_sub_sub_cancel_left,abs_sub_comm (dial u a j Γ p t/4),← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact ⟨div_le_div_of_nonneg_right H.1 (by norm_num),div_le_div_of_nonneg_right H.2 (by norm_num)⟩
  intro i
  have hi : |duration T τ t i| ≤ T := by
    cases i with
    | none => exact ht
    | some k => exact reference_bound hT hτ k
  refine (abs_sub_le _ (coherent (D (duration T τ t i)) j (X p)) _).trans_lt ?_
  refine (add_lt_add (hf i) (q.fringe hl hp hi).1).trans_le ?_
  linarith only [hδ,mul_le_mul_of_nonneg_right hr hτ.le]

def timeShots (T τ v e : ℝ) : ℕ :=
  ⌈Real.log (2 * (Fintype.card (Sample T τ):ℝ) / e) /
    (2 * (v*τ/64 / (Fintype.card (Tag T τ):ℝ))^2)⌉₊ + 1

/-- Calibrate with the same hidden launch at known reference durations.
The decoder sees only tag and parity, with no access to the kick, the
unknown duration, the actual carrier state or a simulated pointer table. -/
theorem Calibrated.time_samples (q : Calibrated u a j Γ b d T δ D X)
    (r : Band u a j b d T ε v Γ) (hτ : 0 < τ) (hδ : δ ≤ v*τ/64)
    (he : 0 < e) (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T) :
    risk (tagged T τ t (fun y => coherent (D y) j (X p)))
      (fun a : Record (Sample T τ) (timeShots T τ v e) => τ ≤ |estimate T τ a - t|) ≤ e := by
  let m := (Fintype.card (Tag T τ):ℝ)
  have hm : 0 < m := by unfold m;exact_mod_cast Fintype.card_pos
  have hv := r.speed
  let B := (2 * (v*τ/64 / m)^2)
  have hb : 0 < B := by unfold B;positivity
  let H := Real.log (2 * (Fintype.card (Sample T τ):ℝ) / e)
  have hN : H / B ≤ (timeShots T τ v e:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let P := fun y => coherent (D y) j (X p)
  have hP := tagged_pos (P:=P) (r.rays p hp).duration hτ ht
    (fun _ hy => (q.probabilities hl hp hy).1)
  refine hoeffding_size (q:=tagged T τ t P) (δ:=0) hP (tagged_total _ _ _ _)
    (Nat.succ_pos _) (show 0 < v*τ/64/m by positivity) (fun _ => by simp) ?_ he ?_
  · intro a ha
    apply not_le.mpr
    let f := fun k : Tag T τ => m * empirical a (k,true)
    change |reference T τ (closest T τ f) - t| < τ
    refine q.time_error r hτ hδ hl hp ht ?_
    intro i
    have h := ha (i,true)
    simp only [tagged,binary,if_true,add_zero] at h
    have hh := (lt_div_iff₀ hm).mp h
    change |m * empirical a (i, true) - P (duration T τ t i)| < v*τ/64
    rw [mul_comm m,← div_mul_cancel₀ (P (duration T τ t i)) hm.ne',← sub_mul,abs_mul,abs_of_pos hm]
    exact hh
  · have h := (div_le_iff₀ hb).mp hN
    unfold B at h
    unfold H at h
    rw [mul_left_comm (timeShots T τ v e:ℝ) (2:ℝ),← mul_assoc (2:ℝ) (timeShots T τ v e:ℝ)] at h
    exact h

#print axioms Calibrated.time_error
#print axioms timeShots
#print axioms Calibrated.time_samples
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
