import Formal.ClockInterveneStationaryCopy

/-! Quantify the independence needed to exclude all stationary fits.
Distance is operational. Test the difference between the joint input and
the product of its marginals with *any* binary quantum effect. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def Close {X : Type} [Fintype X] (ρ σ : Table X) (ε : ℝ) :=
  ∀ F : Table X, Binary F → |(weight ρ F).re - (weight σ F).re| ≤ ε

def Link (ρ : Table Box) (ε : ℝ) := Close ρ (separate ρ) ε

variable {X : Type}

def conjugate (u : X → ℂ) (F : Table X) : Table X :=
  fun i j => conj (u i) * u j * F i j

theorem positive_pull {F : Table X} (u : X → ℂ) (h : Positive F) :
    Positive (conjugate u F) := by
  obtain ⟨D,inst,v,a⟩ := h
  refine ⟨D,inst,fun i k => conj (u i) * v i k,?_⟩
  intro i j
  simp only [conjugate,a i j,mul_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem binary_pull {F : Table X} (u : X → ℂ) (n : ∀ i, u i * conj (u i) = 1)
    (h : Binary F) : Binary (conjugate u F) := by
  refine ⟨positive_pull u h.yes,?_⟩
  have b : diagOne - conjugate u F = conjugate u (diagOne - F) := by
    funext i j
    simp only [Pi.sub_apply,conjugate,diagOne]
    by_cases e : i = j
    · subst j
      rw [mul_comm (conj (u i)),n]
      simp
    simp [e]
  rw [b]
  exact positive_pull u h.no

theorem pull (a b : Bool) (ρ F : Table Box) :
    weight (set a b ρ) F = weight ρ (conjugate (fun i => phase a b i.1) F) := by
  unfold weight set conjugate
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem close_rates {ρ σ : Table Box} {ε : ℝ} (h : Close ρ σ ε) (a b : Bool) :
    |rate (set a b ρ) - rate (set a b σ)| ≤ ε := by
  unfold rate
  rw [pull,pull]
  exact h _ (binary_pull _ (fun _ => phase_unit _ _ _) binary_agree)

theorem correlation_floor {ρ : Table Box} {ε : ℝ} (h : Invariant whole ρ) (q : Link ρ ε) :
    |gap ρ rate| ≤ 2*ε :=
  needed_link h rate ε (fun b => close_rates q b b)

theorem approximate_floor {ρ : Table Box} {ε d : ℝ}
    (h : Invariant whole ρ) (q : Link ρ ε)
    (fit : ∀ a b, |rate (set a b target) - rate (set a b ρ)| ≤ d) :
    1/4 ≤ ε + d := by
  have t := correlation_floor h q
  have x := fit false false
  have y := fit true true
  rw [target_table] at x y
  norm_num at x y
  rw [gap] at t
  linarith [(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp t).2]

def corner (i j : Box) : ℂ :=
  (if i = slot low ∧ j = slot high then 1 else 0) +
  (if i = slot high ∧ j = slot low then 1 else 0)

theorem corner_value (F : Table Box) :
    weight corner F = F (slot high) (slot low) + F (slot low) (slot high) := by
  simp [weight,corner,ite_and,add_mul,sum_add_distrib]

theorem corner_bound {F : Table Box} (h : Binary F) : |(weight corner F).re| ≤ 1 := by
  rw [corner_value,add_re]
  have b := (abs_re_le_norm _).trans (half_effect h (by decide : slot low ≠ slot high))
  have a := (abs_re_le_norm _).trans (half_effect h (by decide : slot high ≠ slot low))
  exact (abs_add_le _ _).trans (by linarith)

theorem link_from_corner {ρ : Table Box} {d : ℝ} (hd : 0 ≤ d)
    (c : ∀ i j, ρ i j - separate ρ i j = (d:ℂ) * corner i j) : Link ρ d := by
  intro F h
  have m : weight ρ F - weight (separate ρ) F = (d:ℂ) * weight corner F := by
    simp only [weight,← sum_sub_distrib,mul_sum,← sub_mul,c,mul_assoc]
  rw [← sub_re,m,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg hd]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (corner_bound h) hd

end ClockNetwork.Intervene.PairTest
