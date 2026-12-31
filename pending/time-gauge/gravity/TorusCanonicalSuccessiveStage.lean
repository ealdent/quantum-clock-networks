import TorusCanonicalSuccessiveSchedule
import TorusCanonicalSuccessiveProcess
/-! # The clock tape and the post-measurement signal in one branch-vector estimate -/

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

def Near (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (C h : ℝ) : Prop :=
  L.Steady P Y h (R.cutoff h) (R.size h) (R.steps h) ∧
  Tracks P L q d y C Y h n (R.size h) (R.steps h)

theorem Ready.near (H : Ready R N q d y C K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Near R (N h) q d y C h := R.steady.and H.tracking

variable {n : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}

theorem Near.tape (H : Near R n q d y C h) (hm : Pair.Matched s β)
    (hx : x ∈ Y) (t : Reading a) :
    ∑ r : R.Tape h, ‖Cascade.W (R.kraus h) r (seat R h β t x) -
      amp R h t r • seat R h β t x‖^2 ≤
        ((R.steps h:ℝ) * (10 * (2 / Spectrum.displacement (R.steps h))))^2 := by
  have hp := displacement_pos (R.steps h)
  have he := Cascade.energy_card (div_pos (by norm_num : (0:ℝ)<2) hp).le
    (H.1 β hm x hx t)
  rw [show (Fintype.card Spectrum.Chip:ℝ) = 10 by simp [Spectrum.Chip]] at he
  exact Cascade.path_bound (R.complete h) (Spectrum.amp_prob (L.expectation t))
    (by positivity) (Real.sqrt_le_iff.mp he).2 (R.steps h)

/-- This bound does not require a lower bound on any port probability, or
even unit norm. That lets us apply it to every unnormalized changed state. -/
theorem Near.stage_bound (H : Near R n q d y C h) (hm : Pair.Matched s β)
    (hx : x ∈ Y) (t : Reading a) (hl : |l| ≤ C) :
    ∑ o : Port R h, ‖stage R n q d y h l o (seat R h β t x) -
      amp R h t o.1 • seat R h β t (act q d y s c t l o.2 x)‖^2 ≤ (R.loss h)^2 := by
  let U := rotor P n q d y h l
  let z := seat R h β t x
  let I := seat R h β t
  let mid (o : Port R h) := amp R h t o.1 • fork U o.2 z
  have hp := displacement_pos (R.steps h)
  have ht := H.tape hm hx t
  let e := 1 / Spectrum.displacement (R.steps h)
  have he : 0 < e := one_div_pos.mpr hp
  have hv : ‖U z - I (pairKick q d y l (epoch s c t) x)‖ ≤ e := H.2 β hm x hx t l hl
  have hmid : ∑ o : Port R h, ‖stage R n q d y h l o z - mid o‖^2 ≤
      ((R.steps h:ℝ) * (10 * (2 / Spectrum.displacement (R.steps h))))^2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) ht
    change ∑ j : Fin 2, ‖fork U j (Cascade.W (R.kraus h) i z) -
      amp R h t i • fork U j z‖^2 ≤ _
    simp_rw [← map_smul (fork U _),← map_sub (fork U _)]
    exact ((fork_complete (rotor_unitary P n q d y h l)).iso _).le
  have hst : ∑ o : Port R h, ‖mid o -
      amp R h t o.1 • I (act q d y s c t l o.2 x)‖^2 ≤ e^2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ r : R.Tape h, R.law h t r * e^2 := by
        apply Finset.sum_le_sum
        intro i _
        change ∑ j : Fin 2, ‖amp R h t i • fork U j (I x) -
          amp R h t i • I (fork (pairKick q d y l (epoch s c t)) j x)‖^2 ≤ _
        simp only [← smul_sub,norm_smul,mul_pow,amp_sq,fork_transfer,← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (R.law_nonneg h t i)
        rw [Fin.sum_univ_two]
        change (‖U z - I (pairKick q d y l (epoch s c t) x)‖ / 2)^2 + _ ≤ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
        unfold z I at *
        nlinarith
      _ = _ := by rw [← Finset.sum_mul,R.law_total,one_mul]
  refine (triangle (by positivity) he.le hmid hst).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  unfold Protocol.loss e
  nlinarith only [show 0 ≤ (R.steps h:ℝ) * (2 / Spectrum.displacement (R.steps h)) by positivity]

#print axioms Ready.near
#print axioms Near.tape
#print axioms Near.stage_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
