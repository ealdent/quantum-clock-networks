import Formal.ClockTrialsCounts
import Formal.ClockTrialsLimit

/-!
A finite list of settings suffices for arbitrary confidence
as soon as some fixed positive accuracy on that list
determines the desired answer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
variable {x : Table J} {F : Law J Y} {k : ℕ} {u v : Y}
open Filter Topology
variable {data : A → Table J} {task : A → Y}
variable {R : Type} [Fintype R] {q : R → J × ℝ} {n : ℕ}

def run (q : R → J × ℝ) (D : (R → ℝ) → Y) (n : ℕ) :=
  schedule q D n univ.toList 0

def Stable (data : A → Table J) (task : A → Y) (q : R → J × ℝ) :=
  ∃ D : (R → ℝ) → Y, ∃ δ > (0:ℝ), ∀ a w,
    (∀ i, |w i - read q (data a) i| ≤ δ) → D w = task a

def Reliable (data : A → Table J) (task : A → Y) (q : R → J × ℝ) :=
  ∃ D : (R → ℝ) → Y, ∀ r : ℝ, 0 < r → ∃ n : ℕ, 0 < n ∧
    ∀ a, 1-r ≤ run q D n (data a) (task a)

theorem budget (q : R → J × ℝ) (D : (R → ℝ) → Y) (n : ℕ) :
    Tree (Fintype.card R*n) (run q D n) := by
  simpa only [run,length_toList,card_univ] using cost q D n univ.toList 0

theorem guarantee (g : ∀ a, Valid (data a)) (z : Stable data task q) :
    ∃ (D : (R → ℝ) → Y) (δ : ℝ), 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ a,
      1 - (Fintype.card R:ℝ)*(2*Real.exp (-2*n*δ^2)) ≤ run q D n (data a) (task a) := by
  obtain ⟨D,δ,e,d⟩ := z
  refine ⟨D,δ,e,fun n b a => ?_⟩
  simpa only [run,length_toList,card_univ] using
    success q D (g a) b e (task a) (d a) univ.toList 0 (by simp)

theorem stable (g : ∀ a, Valid (data a)) (z : Stable data task q) :
    Reliable data task q := by
  obtain ⟨D,δ,e,d⟩ := guarantee g z
  refine ⟨D,fun r b => ?_⟩
  let K : ℝ := Fintype.card R
  obtain ⟨n,x⟩ := exists_nat_gt (Real.log (2*(K+1)/r) / (2*δ^2))
  refine ⟨n+1,by omega,fun a => (sub_le_sub_left ?_ 1).trans (d _ (by omega) a)⟩
  have l : 0 ≤ K := by unfold K; positivity
  have u : 2*(K+1)/r ≤ Real.exp (↑(n+1)*(2*δ^2)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact (div_le_iff₀ (by positivity : 0 < 2*δ^2)).mp (x.le.trans (by exact_mod_cast Nat.le_succ n))
  have v := (div_le_iff₀ b).mp u
  rw [show -2*(↑(n+1):ℝ)*δ^2 = -(↑(n+1)*(2*δ^2)) by ring,Real.exp_neg,
    ← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  change K*2 ≤ _
  linarith

theorem Reliable.better (z : Reliable data task q) : Better data task := by
  obtain ⟨D,d⟩ := z
  obtain ⟨n,_,f⟩ := d (1/4) (by norm_num)
  exact ⟨fixed (budget q D n),fun a => ⟨0,lt_of_lt_of_le (by norm_num) (f a)⟩⟩

end ClockNetwork.ClockTrials
