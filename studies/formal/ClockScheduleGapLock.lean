import Formal.ClockScheduleGapProduct

/-!
A relation between one inter-class frequency and two intra-class frequencies prevents an exactly readable list, regardless of its date spacing.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}


def phases (G : Fin d → ℝ) (τ : Fin m → ℝ) (x : Fin m) (i : Fin d) :=
  spin (G i*τ x)

theorem units (G : Fin d → ℝ) (τ : Fin m → ℝ) : Units (phases G τ) :=
  fun _ _ => ToneRead.unit _

def Lock (m N : ℕ) (G : Fin d → ℝ) :=
  ∃ k l u v w y : Fin d, ∃ n : ℕ, k.val%m ≠ l.val%m ∧
    u.val%m = v.val%m ∧ w.val%m = y.val%m ∧ n ≤ N ∧
    G k-G l = n*((G u-G v)-(G w-G y))

theorem diff (G : Fin d → ℝ) (τ : Fin m → ℝ) (i j : Fin d) (x : Fin m) :
    relative (phases G τ) i j x = spin ((G i-G j)*τ x) := by
  rw [relative,phases,phases,ToneRead.conj_spin,← ToneRead.add,sub_mul,sub_eq_add_neg]

theorem lock (h : d = r*m) (τ : Fin m → ℝ)
    (p : u.val%m = v.val%m) (q : w.val%m = y'.val%m)
    (e : G k-G l = n*((G u-G v)-(G w-G y'))) (x y : Fin m) :
    let A := phases G τ
    ‖relative A k l x - relative A k l y‖^2 ≤ (n:ℝ)^2 * (8*outside A) := by
  let A := phases G τ
  let V := fun j => relative A u v j * conj (relative A w y' j)
  have z (j : Fin m) : relative A k l j = V j ^ n := by
    simp only [V,A,diff,ToneRead.conj_spin,← ToneRead.add,ToneRead.power,e]
    congr 1;ring
  have d' := units G τ
  have t (j : Fin m) : ‖V j‖ = 1 := by
    dsimp only [V,A]
    rw [norm_mul,Complex.norm_conj,unit d',unit d',one_mul]
  dsimp only
  rw [z x,z y]
  exact (squared (t x) (t y) n).trans (mul_le_mul_of_nonneg_left
    (quotient (unit d' _ _ x) (unit d' _ _ y) (drift h d' p x y) (drift h d' q x y))
    (sq_nonneg _))

theorem locked (h : d = r*m) (τ : Fin m → ℝ) (g : Lock m N G) :
    (m:ℝ)^2 ≤ (1+4*(m:ℝ)^2*N^2)*outside (phases G τ) := by
  obtain ⟨k,l,u,v,w,y,n,a,b,c,t,e⟩ := g
  have d' := units G τ
  have z := diameter d' a (lock h τ b c e)
  have q := (sq_nonneg _).trans (external (phases G τ) a)
  have i : (n:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
  linarith only [z,mul_le_mul_of_nonneg_left i (show
    0 ≤ (m:ℝ)^2 * outside (phases G τ) by positivity)]

end ClockNetwork.ScheduleGap
