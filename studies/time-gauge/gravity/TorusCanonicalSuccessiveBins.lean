import TorusCanonicalSuccessiveEvents
/-! # Postselection on one or both displays -/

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

open scoped Classical

theorem flags_unit (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) {x : Fock.Space} (hx : ‖x‖ = 1) (S : Set (Fin 2 × Fin 2)) :
    flags q d y s c r t l v x S ∈ Icc (0:ℝ) 1 := by
  have ht := law_total q d y s c r t l v x
  rw [hx,one_pow] at ht
  unfold flags
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split <;> first | exact sq_nonneg _ | exact le_rfl
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_) ht.le
  split <;> first | exact le_rfl | exact sq_nonneg _

variable {n : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}

theorem Near.conditional (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2))
    (hB : 0 < sample R n q d y h β r t l v x B univ) :
    |sample R n q d y h β r t l v x B S / sample R n q d y h β r t l v x B univ -
      flags q d y s c r t l v x S| ≤ 12 * R.loss h / sample R n q d y h β r t l v x B univ := by
  have hp := H.event hr hm hx hx₁ r t hl hv B S
  have ht := H.event hr hm hx hx₁ r t hl hv B univ
  rw [flags_all,hx₁,one_pow,mul_one,abs_sub_comm] at ht
  have hg := flags_unit q d y s c r t l v hx₁ S
  rw [div_sub' hB.ne',abs_div,abs_of_pos hB]
  apply div_le_div_of_nonneg_right _ hB.le
  refine (abs_sub_le _ (displays R h B r t * flags q d y s c r t l v x S) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg hg.1]
  have hk := mul_le_mul ht hg.2 hg.1 (mul_nonneg (by norm_num) (loss_nonneg R h))
  linarith only [hp,hk]

theorem Ready.postselect (H : Ready R N q d y C K) {b₀ : ℝ} (hb : 0 < b₀) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ r t : Reading a, ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
        ∀ (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)),
        b₀ ≤ sample R (N h) q d y h β r t l v x B univ →
        |sample R (N h) q d y h β r t l v x B S /
          sample R (N h) q d y h β r t l v x B univ - flags q d y s c r t l v x S| < ε := by
  filter_upwards [H.near,R.loss_small.eventually
    (gt_mem_nhds (show 0 < ε*b₀/12 by positivity))] with h hₙ he' β hm x hx hx₁ r t l v hl hv B S hB
  refine (hₙ.conditional H.reach hm hx hx₁ r t hl hv B S (hb.trans_le hB)).trans_lt
    ((div_lt_iff₀ (hb.trans_le hB)).mpr ?_)
  exact lt_of_lt_of_le (by linarith only [he']) (mul_le_mul_of_nonneg_left hB he.le)

#print axioms flags_unit
#print axioms Near.conditional
#print axioms Ready.postselect

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
