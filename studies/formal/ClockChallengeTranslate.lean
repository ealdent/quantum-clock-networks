import Formal.ClockChallengeTest

/-!
A coset through x uses the unprocessed shifts. The next cosets
fix one more coordinate. Independence makes the coordinates unique.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ} {g : Fin n → ℝ}

def disp (g : Fin n → ℝ) (m : Fin n → ℤ) := ∑ i, (m i:ℝ)*g i
def fixed (k : ℕ) (m : Fin n → ℤ) := ∀ i : Fin n, i.val < k → m i = 0

def coset (g : Fin n → ℝ) (k : ℕ) (x : ℝ) : Set ℝ :=
  {y | ∃ m, fixed k m ∧ y = x + disp g m}
def tailSet (g : Fin n → ℝ) (j : Fin n) (x : ℝ) : Set ℝ :=
  {y | ∃ m, fixed j.val m ∧ 0 ≤ m j ∧ y = x + disp g m}
def step (m : Fin n → ℤ) (j : Fin n) (k : ℤ) : Fin n → ℤ :=
  fun i => m i + if i = j then k else 0

theorem unique (t : Independent g) : Function.Injective (disp g) := by
  intro m l a
  have h : disp g (m-l) = 0 := by
    simp only [disp,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr a
  exact funext fun i => sub_eq_zero.mp (t _ h i)

theorem inside (x : ℝ) (k : ℕ) : x ∈ coset g k x :=
  ⟨0,fun _ _ => rfl,by simp [disp]⟩

theorem preserves {m : Fin n → ℤ} {j : Fin n} (h : fixed j.val m) (k : ℤ) :
    fixed j.val (step m j k) := by
  intro i l
  simp [step,h i l,Fin.ne_of_val_ne (ne_of_lt l)]

theorem change (m : Fin n → ℤ) (j : Fin n) (k : ℤ) :
    disp g (step m j k) = disp g m + k * g j := by
  simp [disp,step,add_mul,sum_add_distrib,ite_mul]

theorem same (j : Fin n) (x : ℝ) :
    coset g j.val x = coset g j.val (x+g j) := by
  ext y
  constructor
  · rintro ⟨m,h,rfl⟩
    refine ⟨step m j (-1),preserves h _,?_⟩
    rw [change]
    push_cast
    ring
  rintro ⟨m,h,rfl⟩
  refine ⟨step m j 1,preserves h _,?_⟩
  rw [change]
  push_cast
  ring

end ClockNetwork.Challenge
