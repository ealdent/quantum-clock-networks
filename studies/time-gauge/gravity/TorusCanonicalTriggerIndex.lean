import TorusCanonicalTriggerMesh
/-! # Observable first stopping index and dependence on start phase -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

open scoped Classical
variable {θ φ : ℝ}

/-- A deterministic window of possible first indices on timely paths. -/
def indices (r : Reading a) (k : ℕ) (θ : ℝ) : Set ℕ :=
  {i | i < k ∧ |θ + tick a k * i - r.val| ≤ 2*spacing a k}

theorem indices_disjoint (r : Reading a) (hd : 4*spacing a k < |θ-φ|) :
    Disjoint (indices r k θ) (indices r k φ) := by
  refine Set.disjoint_left.mpr fun i hi hj => (not_le.mpr hd) ?_
  have hi' := abs_le.mp hi.2
  have hj' := abs_le.mp hj.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- An event about the observed first log only. No true endpoint enters
the event selector S. -/
def firstIn (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (S : Set ℕ) : ℝ :=
  ∑ o : Reports R h k, prob R n q d y h β r t l v k g f x o *
    (if mark o.1.1 ∈ S then 1 else 0)

theorem Accurate.first {ha : 0 < a} {f : ℕ → ℕ → Reading a}
    (H : Accurate R n q d y h β r t l v k (line ha θ k) f x ε)
    (hθ : Phase a θ) (hk : 2 ≤ k) (hn : ‖x‖ = 1) {S : Set ℕ}
    {z : ℝ} (hz : z = 1 ∨ z = 0)
    (hs : ∀ i ∈ indices r k θ, (if i ∈ S then (1:ℝ) else 0) = z) :
    |firstIn R n q d y h β r t l v k (line ha θ k) f x S - z| < ε := by
  have hy : (∑ o, prob R n q d y h β r t l v k (line ha θ k) f x o * z) = z := by
    rw [← Finset.sum_mul,prob_sum,hn,one_pow,one_mul]
  refine lt_of_le_of_lt ?_ H.timing
  rw [firstIn,← hy,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  have hp : 0 ≤ prob R n q d y h β r t l v k (line ha θ k) f x o := by
    rw [prob,born]
    exact sq_nonneg _
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  unfold missed
  by_cases hgood : Timely r (spacing a k) k (line ha θ k) o.1.1 ∧
      Timely t (spacing a k) k (f (mark o.1.1)) o.2.1
  · have hmark := hgood.1.2
    rw [line_val ha hθ hk (by have := mark_le o.1.1; omega)] at hmark
    rw [if_pos hgood,hs _ ⟨hgood.1.1,hmark⟩,sub_self,abs_zero]
  · rw [if_neg hgood]
    rcases hz with rfl | rfl <;> split <;> norm_num

#print axioms indices_disjoint
#print axioms Accurate.first

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
