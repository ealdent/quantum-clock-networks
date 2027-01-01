import TorusCanonicalSuccessiveInstrument
/-! # One common scaling for both clock records and the quantum state changes -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 320000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

/-- Control the real instrument on every input in Y, with the very same
clock displacement as used by the protocol. -/
def Tracks (P : Apparatus ρ w D) (L : ArrayClock p b s c a)
    (q : Profile σ) (d : Slot) (y : X) (C : ℝ) (Y : Set Fock.Space)
    (h : ℝ) (n m steps : ℕ) : Prop :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ Y, ∀ t : Reading a, ∀ l, |l| ≤ C →
    ‖rotor P n q d y h l (L.liveAt P h m β t x) -
        L.liveAt P h m β t (pairKick q d y l (epoch s c t) x)‖ ≤
      1 / Spectrum.displacement steps

private theorem transfer (T : Physical) (V W : End) (x z : ↥neutral) :
    ‖(observe T V * observe T W) x - z‖ = ‖(V*W) (T x) - T z‖ := by
  rw [← observe_mul,observe_apply,← T.norm_map (_ - _),map_sub,
    LinearIsometryEquiv.apply_symm_apply]

private theorem launch (P : Apparatus ρ w D) (L : ArrayClock p b s c a)
    (h : ℝ) (m : ℕ) (x : Fock.Space) : L.load P h m x =
      P.measurement.state h (L.scan.write (Spectrum.displacement m) x) := rfl

theorem tracks (P : Apparatus ρ w D) (L : ArrayClock p b s c a)
    (hy : SilentShift L.scan y) (C : ℝ) (hY : IsCompact Y)
    (hp : P.measurement.Fires q d N) (m steps : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Tracks P L q d y C Y h (N h) m steps := by
  let r := Spectrum.displacement m
  have hi := hp.two hp C ((isCompact_singleton (x:=y)).insert (0:X))
    (hY.image (L.scan.write r).continuous) (one_div_pos.mpr (displacement_pos steps))
  filter_upwards [hi] with h hh β hm x hx t l hl
  have he := hh β hm (L.scan.write r x) (mem_image_of_mem _ hx) t t 0 (by simp) y
    (by simp) l (-l) hl (by rwa [abs_neg])
  have hz : Commute (pairKick q d y l (epoch s c t)) (L.scan.write r) :=
    Spectrum.Spectator.commutes hy q d l r (epoch s c t)
  rw [P.fire_eq,P.fire_eq,transfer] at he
  have hrot : pairKick q d y l (epoch s c t) (L.scan.write r x) =
      L.scan.write r (pairKick q d y l (epoch s c t) x) :=
    congrArg (fun T : Device => T x) hz.eq
  unfold pairKick at hrot
  rw [hrot] at he
  unfold Spectrum.ArrayClock.liveAt rotor pairKick
  rw [launch,launch]
  exact he.le

structure Ready (R : Protocol P L Y) (N : ℝ → ℕ) (q : Profile σ) (d : Slot)
    (y : X) (C : ℝ) (K : Set Fock.Space) : Prop where
  grow : Tendsto N (𝓝[>] (0:ℝ)) atTop
  reach : Reaches q d y s c a C K Y
  tracking : ∀ᶠ h : ℝ in 𝓝[>] 0, Tracks P L q d y C Y h (N h) (R.size h) (R.steps h)

/-- The compact set includes the unnormalized states *after* the first
measurement. The clock size, both tape lengths, kick cutoff and carrier are
fixed before choosing the two scales, strengths, frame or signal. -/
theorem schedule (P : Apparatus ρ w D) (L : ArrayClock p b s c a)
    (q : Profile σ) (d : Slot) (hy : SilentShift L.scan y) (hc : c ≠ 0)
    (C : ℝ) (hK : IsCompact K) :
    ∃ (Y : Set Fock.Space) (N : ℝ → ℕ) (R : Protocol P L Y),
      IsCompact Y ∧ Ready R N q d y C K := by
  obtain ⟨Y,hY,hreach⟩ := reaches q d y s c a C hK
  obtain ⟨N,hN,hp,_⟩ := P.measurement.fire_pair q q d d hc
  choose m hm k hk hh using L.resolve_overlay P hc hY
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs (n : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0, k n ≤ P.level h ∧
      (L.Steady P Y h (k n) (m n) n ∧ L.Clear P Y h (m n) n) ∧
      h * Spectrum.displacement (m n)^2 < 1/((n:ℝ)+1) ∧
      Tracks P L q d y C Y h (N h) (m n) n :=
    (P.schedule.grows.eventually (eventually_ge_atTop (k n))).and ((hh n).and
      (((h0.mul_const (Spectrum.displacement (m n)^2)).eventually
        (gt_mem_nhds (by rw [zero_mul]; positivity))).and (tracks P L hy C hY hp (m n) n)))
  obtain ⟨n,hn,ho⟩ := Pair.Sequence.diagonal _ hs
  have hl : Tendsto (fun h => h * Spectrum.displacement (m (n h))^2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn) ?_
      (ho.mono fun _ hh => hh.2.2.1.le)
    filter_upwards [self_mem_nhdsWithin] with h hp'
    exact mul_nonneg (show 0 < h from hp').le (sq_nonneg _)
  exact ⟨Y,N,⟨n,m ∘ n,k ∘ n,hn,ho.mono (fun _ h₁ => ⟨hm _,hk _,h₁.1⟩),
    ho.mono (fun _ h₁ => h₁.2.1.1),ho.mono (fun _ h₁ => h₁.2.1.2),hl⟩,
    hY,hN,hreach,ho.mono fun _ h₁ => h₁.2.2.2⟩

#print axioms tracks
#print axioms schedule

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
