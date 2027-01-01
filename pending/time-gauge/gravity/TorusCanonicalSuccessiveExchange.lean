import TorusCanonicalSuccessiveInstrument
/-! # Tuning actual two-position tidal probes to anticommute -/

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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open ADM.Slice.LocalAction.Torus (chord chord_lower chord_symm chord_le_one)
open Fock.Pulse (localUnitary)
open Measurement (signal)
open Causal (exchange outside tune twist)

/-- The two off-diagonal exchanges are spacelike, leaving the two co-centered
phases. This uses no commutation of pulses at the same epoch. -/
theorem pair_exchange (q : Profile σ) (d : Slot) {r t : Reading a}
    (ha : σ + σ + |epoch s c t - epoch s c r| / 2 < chord 0 y)
    (l v : ℝ) :
    pairKick q d y l (epoch s c r) * pairKick q d y v (epoch s c t) =
      (twist l v (signal q q d d s c r t 0 0))^2 •
        (pairKick q d y v (epoch s c t) * pairKick q d y l (epoch s c r)) := by
  let A := localUnitary q d l (epoch s c r) 0
  let B := localUnitary q d (-l) (epoch s c r) y
  let U := localUnitary q d v (epoch s c t) 0
  let V := localUnitary q d (-v) (epoch s c t) y
  let w := twist l v (signal q q d d s c r t 0 0)
  have hb : σ + σ + |epoch s c t - epoch s c r| / 2 < chord y 0 := by
    rw [chord_symm]; exact ha
  have e1 : A*U = w • (U*A) := exchange ..
  have e2 : B*V = w • (V*B) := by
    have he := exchange q q d d s c r t y y (-l) (-v)
    have hd : signal q q d d s c r t y y = signal q q d d s c r t 0 0 := by
      simp only [Measurement.signal,sub_self]
    rw [hd,show twist (-l) (-v) = twist l v by
      funext k; unfold twist; simp only [Complex.ofReal_neg,neg_neg,mul_neg,neg_mul]] at he
    exact he
  have e3 : A*V = V*A := by
    have he := exchange q q d d s c r t 0 y l (-v)
    rwa [outside ha,one_smul] at he
  have e4 : B*U = U*B := by
    have he := exchange q q d d s c r t y 0 (-l) v
    rwa [outside hb,one_smul] at he
  change A*B*(U*V) = w^2 • (U*V*(A*B))
  rw [mul_assoc A B,← mul_assoc B U,e4,mul_assoc U B,← mul_assoc A U,
    e1,e2,smul_mul_assoc,mul_smul_comm,smul_smul,← sq,
    mul_assoc U A,← mul_assoc A V,e3,mul_assoc V A,← mul_assoc U V]

theorem tune_pair {r t : Reading a}
    (hs : signal q q d d s c r t 0 0 ≠ 0)
    (ha : σ + σ + |epoch s c t - epoch s c r| / 2 < chord 0 y)
    {v : ℝ} (hv : v ≠ 0) :
    ∃ l : ℝ, pairKick q d y l (epoch s c r) * pairKick q d y v (epoch s c t) =
      -(pairKick q d y v (epoch s c t) * pairKick q d y l (epoch s c r)) := by
  let m := -π/(v*(signal q q d d s c r t 0 0).im)
  refine ⟨m/2,?_⟩
  have hh : (twist (m/2) v (signal q q d d s c r t 0 0))^2 = -1 := by
    refine Eq.trans ?_ (tune hs hv)
    change _ = twist v m _
    unfold twist
    rw [sq,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [pair_exchange q d ha,hh]
  exact neg_one_smul ℂ (pairKick q d y v (epoch s c t) * pairKick q d y (m/2) (epoch s c r))

/-- There is room for disjoint smearings inside any prescribed marked patch. -/
theorem patch (L : ArrayClock p b s c a) {radius : ℝ} (hr : 0 < radius) :
    ∃ y : X, SilentShift L.scan y ∧ ‖y‖ < radius ∧
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ + σ < chord 0 y := by
  obtain ⟨y,hy,hn,hs,hπ⟩ := Spectrum.Spectator.transverse L.scan hr
  have hn' : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := hn'
  have h₀ : 0 < chord 0 y := by
    have hu : |(0:X) i - y i| < π := by
      simpa only [Pi.zero_apply,zero_sub,abs_neg,Real.norm_eq_abs] using
        (norm_le_pi_norm y i).trans_lt hπ
    exact (div_pos (abs_pos.mpr (by simpa only [Pi.zero_apply,zero_sub,neg_ne_zero]
      using hi)) Real.pi_pos).trans_le (chord_lower 0 y i hu.le)
  exact ⟨y,hy,hs,chord 0 y / 3,by positivity,by linarith [chord_le_one 0 y],by linarith⟩

#print axioms pair_exchange
#print axioms tune_pair
#print axioms patch

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
