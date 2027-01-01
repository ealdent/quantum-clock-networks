import TorusCanonicalSuccessiveHistory
/-! # Outcome events after both displays -/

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

/-- Any joint set of the two reported scale values may be used. -/
def displays (R : Protocol P L Y) (h : ℝ) (B : Set (ℝ × ℝ)) (r t : Reading a) :=
  ∑ i : R.Tape h, ∑ j : R.Tape h,
    if (L.display i,L.display j) ∈ B then R.law h r i * R.law h t j else 0

def flags (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) (S : Set (Fin 2 × Fin 2)) :=
  ∑ i, ∑ j, if (i,j) ∈ S then law q d y s c r t l v x i j else 0

def sample (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (x : Fock.Space)
    (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)) : ℝ :=
  ∑ o : Record R h,
    if (L.display o.1.1,L.display o.2.1) ∈ B ∧ (o.1.2,o.2.2) ∈ S then
      ev (R.live h β r x) (outcome (process R n q d y h β r t l v) o) else 0

theorem displays_all (R : Protocol P L Y) (h : ℝ) (r t : Reading a) :
    displays R h univ r t = 1 := by
  simp only [displays,mem_univ,if_true,← Finset.mul_sum,R.law_total,mul_one]

theorem flags_all (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) :
    flags q d y s c r t l v x univ = ‖x‖^2 := by
  simp only [flags,mem_univ,if_true,law_total]

theorem split (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (x : Fock.Space)
    (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)) :
    ∑ o : Record R h,
      (if (L.display o.1.1,L.display o.2.1) ∈ B ∧ (o.1.2,o.2.2) ∈ S then
        target R q d y h r t l v x o else 0) =
      displays R h B r t * flags q d y s c r t l v x S := by
  simp only [Fintype.sum_prod_type,displays,flags,target,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun m _ => ?_
  by_cases h₁ : (L.display i,L.display j) ∈ B <;> by_cases h₂ : (k,m) ∈ S <;> simp [h₁,h₂]

variable {n : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}

theorem Near.event (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (r t : Reading a)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)) :
    |sample R n q d y h β r t l v x B S -
      displays R h B r t * flags q d y s c r t l v x S| ≤ 6 * R.loss h := by
  rw [sample,← split,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (Finset.sum_le_sum fun o _ => ?_) (H.joint hr hm hx hx₁ r t hl hv))
  split_ifs
  · exact le_rfl
  · rw [sub_zero,abs_zero]
    exact abs_nonneg _

theorem sample_unit (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (hx : ‖x‖ = 1)
    (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2)) :
    sample R n q d y h β r t l v x B S ∈ Icc (0:ℝ) 1 := by
  unfold sample
  simp_rw [born]
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  have ht := (process_complete R n q d y h β r t l v).iso (R.live h β r x)
  rw [R.live_norm,hx,one_pow] at ht
  refine le_trans (Finset.sum_le_sum fun _ _ => ?_) ht.le
  split_ifs <;> first | exact le_rfl | exact sq_nonneg _

#print axioms displays_all
#print axioms flags_all
#print axioms split
#print axioms Near.event
#print axioms sample_unit

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
