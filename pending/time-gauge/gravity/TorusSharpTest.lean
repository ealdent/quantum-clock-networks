import TorusSharpTestPure
import TorusSharpEscapeFlow

/-! # No prescribed finite copy count certifies the sharp shear error -/
noncomputable section
namespace ADM.Quantum.Sharp.Free

open Filter
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Localized Initialized)
open Osgood (packetState)
open Motion (Input label)
open Motion.Moving (Segment Corresponds)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

universe e

namespace Test

/-- A single witness works for every one-copy test and every joint test on
at most m independent preparations, with arbitrary observation times.
The product overlap condition allows common isometric processing. -/
structure Hidden (m : ℕ) (δ : ℝ) (x y : ℝ → ↥neutral) : Prop where
  unit : ∀ t, ‖x t‖ = 1 ∧ ‖y t‖ = 1
  single : ∀ t, Bound δ (x t) (y t)
  joint : ∀ {n : ℕ}, n ≤ m → ∀ (τ : Fin n → ℝ)
    {F : Type e} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {X Y : F},
    ‖X‖ = 1 → ‖Y‖ = 1 →
    ‖⟪X,Y⟫_ℂ‖ = ∏ i, ‖⟪x (τ i),y (τ i)⟫_ℂ‖ → Bound δ X Y

theorem Hidden.repeated {m n : ℕ} {δ : ℝ} {x y : ℝ → ↥neutral}
    (h : Hidden.{e} m δ x y) (hn : n ≤ m) (t : ℝ)
    {F : Type e} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {X Y : F}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (he : ⟪X,Y⟫_ℂ = ⟪x t,y t⟫_ℂ ^ n) :
    Bound δ X Y :=
  h.joint hn (fun _ => t) hX hY (by simp [he,norm_pow])

/-- Tolerance in single-system norm. No regularity of the sample count or
of the desired measurement tolerance is needed. -/
def radius (m : ℕ) (δ h : ℝ) := min δ h / (2 * Real.sqrt (m+1 : ℝ))

theorem radius_pos (m : ℕ) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    0 < radius m δ h := by
  unfold radius
  exact div_pos (lt_min hδ hh) (by positivity)

theorem radius_limit (m : ℝ → ℕ) (δ : ℝ → ℝ) (hd : ∀ h > 0, 0 < δ h) :
    Tendsto (fun h => radius (m h) (δ h) h) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (radius_pos _ (hd h hh) hh).le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have hs : 1 ≤ Real.sqrt (m h + 1 : ℝ) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold radius
    exact (div_le_self (le_min (hd h hh).le hh.le) (by linarith only [hs])).trans
      (min_le_right _ _)

theorem hidden_of_close {m : ℕ} {δ h : ℝ} {x y : ℝ → ↥neutral}
    (hδ : 0 < δ) (hh : 0 < h) (hx : ∀ t, ‖x t‖ = 1) (hy : ∀ t, ‖y t‖ = 1)
    (he : ∀ t, ‖x t - y t‖ ≤ radius m δ h) : Hidden.{e} m δ x y := by
  have hb (n : ℕ) (hn : n ≤ m+1) :
      2 * Real.sqrt n * radius m δ h ≤ δ := by
    have hle : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num : (0:ℝ) ≤ 2))
      (radius_pos m hδ hh).le).trans ?_
    rw [radius,mul_div_cancel₀ _ (by positivity)]
    exact min_le_left _ _
  have hp {n : ℕ} (hn : n ≤ m + 1) (τ : Fin n → ℝ)
      {F : Type e} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {X Y : F}
      (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
      (hprod : ‖⟪X,Y⟫_ℂ‖ = ∏ i, ‖⟪x (τ i),y (τ i)⟫_ℂ‖) :
      Bound δ X Y := by
    intro A hA
    exact (product (u := fun i => x (τ i)) (v := fun i => y (τ i))
      (fun i => hx (τ i)) (fun i => hy (τ i)) (radius_pos m hδ hh).le
      (fun i => he (τ i)) hX hY hprod hA).trans (hb n hn)
  refine ⟨fun t => ⟨hx t,hy t⟩,?_,fun hn => hp (Nat.le_succ_of_le hn)⟩
  intro t A hA
  have h1 := copies (m := 1) (hx t) (hy t) (hx t) (hy t) (pow_one _).symm hA
  exact h1.trans ((mul_le_mul_of_nonneg_left (he t) (by positivity)).trans
    (hb 1 (Nat.succ_le_succ (Nat.zero_le _))))

end Test

variable {a c s T ε : ℝ} {u : Atlas s c} {α : Labels} {ψ : ℝ → ↥neutral}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {γ : ℝ → Input}

/-- The escaping preparation is chosen after the copy budget and accuracy,
before the measurement space, copy times, encodings and joint observables. -/
theorem escape_test_at (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (T : ℝ) (R : ℝ → ℝ) (m : ℝ → ℕ) (δ : ℝ → ℝ)
    (hd : ∀ h > 0, 0 < δ h) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧
        Test.Hidden.{e} (m h) (δ h) (packetState β ρ w (fun h => j (z h)) h)
          (packetState β ρ w ψ h)) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) := by
  obtain ⟨z,hz,he,hu⟩ := escape_flow_at β ρ w hp T R
    (fun h => Test.radius (m h) (δ h) h) (fun h hh => Test.radius_pos _ (hd h hh) hh)
    (Test.radius_limit m δ hd)
  refine ⟨z,hz,fun h hh => ⟨(he h hh).1,?_⟩,hu⟩
  exact Test.hidden_of_close (hd h hh) hh
    (fun t => by rw [packetState,LinearIsometryEquiv.norm_map,hz.unit h hh])
    (fun t => by rw [packetState,LinearIsometryEquiv.norm_map,hp.unit h hh]) (he h hh).2

theorem escape_test (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hp : Localized α ψ) (T : ℝ) (R : ℝ → ℝ) (m : ℝ → ℕ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧
        Test.Hidden.{e} (m h) h (packetState β ρ w (fun h => j (z h)) h)
          (packetState β ρ w ψ h)) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) :=
  escape_test_at β ρ w hp T R m id (fun _ hh => hh)

/-- Operational separation of localization from control of sharp fluctuations.
Both preparations propagate on the same classical orbit. The first tracks all
ten sharp fields, the second fails to track any trajectory. -/
theorem escape_test_contrast (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) (R : ℝ → ℝ) (m : ℝ → ℕ)
    (δ : ℝ → ℝ) (hd : ∀ h > 0, 0 < δ h) :
    SharpTracks T γ ρ (packetState β ρ w ψ) ∧
    ∃ z : ℝ → D, Localized (label β ρ γ 0) (fun h => j (z h)) ∧
      (∀ h > 0, WaveLe (j (z h)) (ψ h) ∧
        Test.Hidden.{e} (m h) (δ h) (packetState β ρ w (fun h => j (z h)) h)
          (packetState β ρ w ψ h)) ∧
      Unresolved T ρ R (packetState β ρ w (fun h => j (z h))) ∧
      (∀ η, ¬ SharpTracks T η ρ (packetState β ρ w (fun h => j (z h)))) ∧
      ¬ Initialized (label β ρ γ 0) (fun h => j (z h)) ∧
      ∃ F, Osgood.Propagates T β ρ w F (label β ρ γ) ψ ∧
        Osgood.Propagates T β ρ w F (label β ρ γ) (fun h => j (z h)) := by
  obtain ⟨z,hz,he,hu⟩ := escape_test_at.{e} β ρ w hi.localized T
    (fun h => max (R h) 1) m δ hd
  have hn (η : ℝ → Input) :
      ¬ SharpTracks T η ρ (packetState β ρ w (fun h => j (z h))) :=
    no_tracking q.time (Eventually.of_forall fun h => le_max_right _ _) hu
  obtain ⟨F,_,hF⟩ := hc β ρ
  refine ⟨sharp_tracks q hc hi,z,hz,he,?_,hn,
    fun hz' => hn γ (sharp_tracks q hc hz'),F,hF _ hi.localized,hF _ hz⟩
  intro h hh t ht i
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hu h hh t ht i
  exact ⟨⟨a,ha,fun c => lt_of_le_of_lt (le_max_left _ _) (ha' c)⟩,
    ⟨b,hb,fun c => lt_of_le_of_lt (le_max_left _ _) (hb' c)⟩⟩

#print axioms escape_test_contrast
#print axioms Test.Hidden.repeated
#print axioms Test.hidden_of_close
#print axioms escape_test_at
#print axioms escape_test

end ADM.Quantum.Sharp.Free
