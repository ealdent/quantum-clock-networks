import Formal.ClockWindowCertCell

/-!
A finite cover by adjacent closed cells certifies the continuum.
The far right endpoint belongs to the final cell, so no sample at
an extra grid point is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

theorem grid {t h : ℝ} (j : 0 < h) (n : ℕ) (b : 0 < n)
    (u : t ∈ Set.Icc 0 (n*h)) :
    ∃ k < n, ∃ v ∈ Set.Icc (0:ℝ) 1, t = k*h+h*v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases p : t ≤ n*h ∧ 0 < n
    · obtain ⟨k,d,v,l,e⟩ := ih p.2 ⟨u.1,p.1⟩
      exact ⟨k,by omega,v,l,e⟩
    have q : n*h ≤ t := by
      by_cases d : n = 0
      · simpa [d] using u.1
      exact le_of_not_ge fun a => p ⟨a,Nat.pos_of_ne_zero d⟩
    refine ⟨n,by omega,(t-n*h)/h,⟨div_nonneg (sub_nonneg.mpr q) j.le,?_⟩,?_⟩
    · have a := u.2
      rw [Nat.cast_succ] at a
      exact (div_le_iff₀ j).mpr (by linarith)
    rw [mul_div_cancel₀ _ j.ne']
    ring

variable [Fintype G]

def Negative (ω : G → ℝ) (T : ℝ) :=
  ∃ (c : G → ℝ) (n : ℕ) (h : ℝ), 0 < n ∧ 0 < h ∧ T/2 = n*h ∧
    ∀ k < n, Nonempty (Cell ω c (k*h) h)

theorem Negative.sound {T : ℝ} (d : Negative ω T) : ¬feasible ω (T/2) := by
  obtain ⟨c,n,h,p,j,b,y⟩ := d
  rw [b]
  apply exclude c
  intro t l
  obtain ⟨k,w,v,q,rfl⟩ := grid j n p l
  obtain ⟨z⟩ := y k w
  exact z.sound q

end ClockNetwork.WindowCert
