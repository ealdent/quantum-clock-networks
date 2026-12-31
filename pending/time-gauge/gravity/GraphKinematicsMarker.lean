import GraphKinematicsInfinitesimal

/-! # Recovering a spatial chart from marks with separated amplitudes -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker

variable {X : Type} {p : ℕ → X} {c : ℕ → ℝ} {m : X → ℝ}

/-- Detector at each point of the observed spatial manifold. Only
comparability of amplitudes is needed, with an unknown factor per surface. -/
structure Marked (p : ℕ → X) (c : ℕ → ℝ) (m : X → ℝ) (g : X → X) : Prop where
  localizes : ∀ x, 0 < m x → ∃ i, g (p i) = x
  comparable : ∃ C : ℝ, 0 < C ∧ ∀ i,
    c i ≤ C * m (g (p i)) ∧ m (g (p i)) ≤ C * c i

structure Separated (c : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  gap : ∀ n : ℕ, ((n:ℝ)+2)*c (n+1) ≤ c n

namespace Separated

theorem decreasing (h : Separated c) : Antitone c := by
  refine antitone_nat_of_succ_le fun n => le_trans ?_ (h.gap n)
  exact le_mul_of_one_le_left (h.pos _).le (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])

theorem separate (h : Separated c) {i j : ℕ} (hij : i < j) :
    ((j:ℝ)+1)*c j ≤ c i := by
  cases j with
  | zero => omega
  | succ n =>
    have ht := (h.gap n).trans (h.decreasing (Nat.le_of_lt_succ hij))
    rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num]
    exact ht

theorem unique (h : Separated c) {i j : ℕ} {B : ℝ} (hi : B < (i:ℝ)+1)
    (h₁ : c i ≤ B * c j) (h₂ : c j ≤ B * c i) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · have hj : B < (j:ℝ)+1 := by
      linarith [show (i:ℝ) < j by exact_mod_cast h']
    exact ((mul_lt_mul_of_pos_right hj (h.pos j)).not_ge
      ((h.separate h').trans h₁)).elim
  · exact h'
  · exact ((mul_lt_mul_of_pos_right hi (h.pos i)).not_ge
      ((h.separate h').trans h₂)).elim

end Separated

variable {g f : X → X}

theorem agree_tail (hc : Separated c) (hg : Marked p c m g) (hf : Marked p c m f) :
    ∀ᶠ i : ℕ in atTop, g (p i) = f (p i) := by
  obtain ⟨C,hC,k⟩ := hg.comparable
  obtain ⟨D,hD,l⟩ := hf.comparable
  obtain ⟨N,hN⟩ := exists_nat_gt (C*D)
  filter_upwards [eventually_ge_atTop N] with i hi
  have hpos : 0 < m (g (p i)) := pos_of_mul_pos_right
    ((hc.pos i).trans_le (k i).1) hC.le
  obtain ⟨j,hj⟩ := hf.localizes _ hpos
  have hj' := l j
  rw [hj] at hj'
  have hbound : C*D < (i:ℝ)+1 := by
    have he : (N:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hij := hc.unique (i:=i) (j:=j) hbound
    ((k i).1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj'.2 hC.le))
    (hj'.1.trans (by rw [mul_comm C D,mul_assoc]; exact mul_le_mul_of_nonneg_left (k i).2 hD.le))
  subst j
  exact hj.symm

/-- Exact recovery of the whole chart. No ordering or normalization
assumption on the finitely many large marks is needed. -/
theorem recover [TopologicalSpace X] [T2Space X] (hc : Separated c)
    (hp : ∀ N, Dense (p '' Set.Ici N))
    (hg : Marked p c m g) (hf : Marked p c m f)
    (h₁ : Continuous g) (h₂ : Continuous f) : g = f := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (agree_tail hc hg hf)
  funext x
  apply closure_minimal _ (isClosed_eq h₁ h₂) (hp N x)
  rintro _ ⟨i,hi,rfl⟩
  exact hN i hi

end Marker
#print axioms Marker.agree_tail
#print axioms Marker.recover
end ADM.GraphKinematics
