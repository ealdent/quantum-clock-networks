import TorusCanonicalSuccessiveModel
import TorusCanonicalSuccessiveStage
/-! # Uniform unnormalized post-measurement states for two successive records -/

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

variable {n : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}

/-- Keep all phases and all outcomes. The estimate includes the state left
after the second measurement, so tests of later disturbance remain possible. -/
theorem Near.history (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) :
    ∑ o : Record R h, ‖process R n q d y h β r t l v o (R.live h β r x) -
      ideal R q d y h β r t l v x o‖^2 ≤ (3 * R.loss h)^2 := by
  let A := stage R n q d y h l
  let B := stage R n q d y h v
  let i₁ := seat R h β r
  let i₂ := seat R h β t
  let T := move ρ w h β r t
  let z (i : Fin 2) := act q d y s c r l i x
  let mid (o : Record R h) := B o.2 (T (amp R h r o.1.1 • i₁ (z o.1.2)))
  have ho : Complete B := stage_complete ..
  have h₁ : ∑ o : Record R h, ‖process R n q d y h β r t l v o (R.live h β r x) -
      mid o‖^2 ≤ (R.loss h)^2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (H.stage_bound hm (hr.1 hx) r hl)
    change ∑ j : Port R h, ‖B j (T (A i (i₁ x))) - B j (T (amp R h r i.1 • i₁ (z i.2)))‖^2 ≤ _
    simp_rw [← map_sub]
    rw [ho.iso]
    exact (congrArg (fun u : ℝ => u^2) (move_norm ρ w h β r t _)).le
  have h₂ : ∑ o : Record R h, ‖mid o - ideal R q d y h β r t l v x o‖^2 ≤
      (2 * R.loss h)^2 := by
    rw [Fintype.sum_prod_type]
    have hk (i : Port R h) :
        ∑ j : Port R h, ‖mid (i,j) - ideal R q d y h β r t l v x (i,j)‖^2 ≤
          R.law h r i.1 * (R.loss h)^2 := by
      simp only [mid,T,i₁,ideal,map_smul,move_seat,mul_smul,← smul_sub,norm_smul,
        mul_pow,amp_sq,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (H.stage_bound hm (hr.2 x hx r l hl i.2) t hv)
        (R.law_nonneg h r i.1)
    refine (Finset.sum_le_sum fun i _ => hk i).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,Finset.sum_add_distrib,← Finset.sum_mul,R.law_total]
    nlinarith [sq_nonneg (R.loss h)]
  have h0 := loss_nonneg R h
  exact (triangle h0 (by positivity) h₁ h₂).trans_eq (by ring)

theorem Near.joint (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) :
    ∑ o : Record R h, |ev (R.live h β r x) (outcome (process R n q d y h β r t l v) o) -
      target R q d y h r t l v x o| ≤ 6 * R.loss h := by
  have hp := (process_complete R n q d y h β r t l v).iso (R.live h β r x)
  rw [R.live_norm,hx₁,one_pow] at hp
  have ht : ∑ o, ‖ideal R q d y h β r t l v x o‖^2 = 1 := by
    simp_rw [ideal_sq]
    rw [target_total,hx₁,one_pow]
  have h₀ := loss_nonneg R h
  have hu := variation hp ht (by positivity) (H.history hr hm hx r t hl hv)
  simp_rw [ideal_sq] at hu
  simp_rw [born]
  exact hu.trans_eq (by ring)

theorem Ready.uniform (H : Ready R N q d y C K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ r t : Reading a, ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
        ∑ o : Record R h, |ev (R.live h β r x)
          (outcome (process R (N h) q d y h β r t l v) o) -
          target R q d y h r t l v x o| < ε := by
  filter_upwards [H.near,R.loss_small.eventually (gt_mem_nhds (show 0 < ε/6 by positivity))]
    with h hₙ he' β hm x hx hx₁ r t l v hl hv
  exact (hₙ.joint H.reach hm hx hx₁ r t hl hv).trans_lt (by linarith)

#print axioms Near.history
#print axioms Near.joint
#print axioms Ready.uniform

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
