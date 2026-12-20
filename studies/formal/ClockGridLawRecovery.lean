import Formal.ClockGridLawHarmonics

/-!
Exact nonasymptotic identification of centered spectra from n adjacent cycles. The first one, with a repeated label, supplies an overlap magnitude. Sizes may differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

def Equal (p f : X → ℝ) (q g : Y → ℝ) (t : ℝ) (n : ℕ) :=
  ∀ k < n, profile p f t k = profile q g t k

theorem normalized (s : ∑ i, p i = 1) (f : X → ℝ) (t : ℝ) :
    spectrum p f t 0 = 1 := by
  rw [spectrum,Nat.cast_zero,zero_mul,OddLag.zero s]

theorem determine (s : ∑ i, p i = 1) (r : ∑ j, q j = 1) (z : 0 < t)
    (l : ∀ i, 0 ≤ p i) (h : 0 < n) (a : Short f t n) (b : Near g t)
    (c : Fintype.card X + Fintype.card Y ≤ 2*n+1) (e : Equal p f q g t n) :
    OddLag.mass p (center p f) = OddLag.mass q (center q g) := by
  have w := alive s l a
  obtain ⟨u,v,m⟩ := propagate h (w 1 h) (fun i j => w i j.le)
    (normalized s f t) (normalized r g t) e
  have y : (1 : ℂ) * conj 1 = 1 := by simp
  refine centered_law s r z (near h a) b v y (unique (nodes v f t) (nodes y g t) c ?_)
  intro j d
  rw [moments,moments,one_pow,one_mul,m j d]

theorem centered (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    profile p f t k = OddBend.split p (center p f) ((k+1:ℝ)*t) t := by
  rw [← OddBend.translate,point,OddPower.triangle,OddPower.triangle]
  simp only [mul_one,one_mul,add_mul,add_sub_cancel_right]

theorem invariant (e : OddLag.mass p (center p f) = OddLag.mass q (center q g))
    (t : ℝ) (n : ℕ) : Equal p f q g t n := by
  intro k _
  simp only [centered,OddBend.split,OddProbe.wave e]

theorem identification (s : ∑ i, p i = 1) (r : ∑ j, q j = 1) (z : 0 < t)
    (l : ∀ i, 0 ≤ p i) (h : 0 < n) (a : Short f t n) (b : Near g t)
    (c : Fintype.card X + Fintype.card Y ≤ 2*n+1) :
    Equal p f q g t n ↔ OddLag.mass p (center p f) = OddLag.mass q (center q g) :=
  ⟨determine s r z l h a b c,fun e => invariant e t n⟩

end ClockNetwork.GridLaw
