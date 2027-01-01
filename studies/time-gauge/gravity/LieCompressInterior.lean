import LieCompressLadder

/-! # Every higher commutator vanishes away from the upper cutoff -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

namespace Oscillator

/-- The canonical bracket table is scalar. -/
def signal (q : Bracket Bool) := canonical q 0 0

private theorem degree_two (q : Bracket Bool) (h : q.degree = 2) :
    ∃ a b, q = .comm (.gen a) (.gen b) := by
  have one_gen (p : Bracket Bool) (hp : p.degree = 1) : ∃ i, p = .gen i := by
    cases p with
    | gen i => exact ⟨i,rfl⟩
    | comm x y =>
      rw [Bracket.degree] at hp
      have hx := x.positive
      have hy := y.positive
      omega
  cases q with
  | gen a => simp [Bracket.degree] at h
  | comm x y =>
    rw [Bracket.degree] at h
    have hx := x.positive
    have hy := y.positive
    obtain ⟨a,rfl⟩ := one_gen x (by omega)
    obtain ⟨b,rfl⟩ := one_gen y (by omega)
    exact ⟨a,b,rfl⟩

private theorem canonical_charge (a b : Bool) : canonical (.comm (.gen a) (.gen b)) =
    charge a b • (1 : Mat ℕ) := by
  cases a <;> cases b
  · simp [canonical,Bracket.expand,charge]
  · rw [show Bracket.comm (.gen false) (.gen true) = central from rfl,canonical_central]
    simp only [charge,covariance_table,if_true,if_false,Bool.false_eq_true,Bool.true_eq_false]
    congr 1
    ring
  · have h : canonical (.comm (.gen true) (.gen false)) = -canonical central := by
      simp only [canonical,central,Bracket.expand,List.cons_append,List.nil_append,neg_sub]
    rw [h,canonical_central,← neg_smul]
    simp only [charge,covariance_table,if_true,if_false,Bool.false_eq_true,Bool.true_eq_false]
    congr 1
    ring
  simp [canonical,Bracket.expand,charge]

theorem canonical_scalar (q : Bracket Bool) :
    canonical q = signal q • (1 : Mat ℕ) := by
  unfold signal
  by_cases h : q.degree = 2
  · obtain ⟨a,b,rfl⟩ := degree_two q h
    simp [canonical_charge]
  rw [canonical_other q h,Matrix.zero_apply,zero_smul]

theorem signal_charge (a b : Bool) : signal (.comm (.gen a) (.gen b)) = charge a b := by
  simp [signal,canonical_charge]

variable {d : ℕ}
private def Width (A : Mat (Level d)) (m : ℕ) :=
  ∀ i j : Level d, A i j ≠ 0 → i.val ≤ j.val + m

private theorem width_mul {A B : Mat (Level d)} {m n : ℕ} (ha : Width A m)
    (hb : Width B n) : Width (A*B) (m+n) := by
  intro i j h
  by_contra! hn
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : B k j = 0
  · rw [hk,mul_zero]
  have hb' := hb k j hk
  have ha' : A i k = 0 := by
    by_contra hu
    have := ha i k hu
    omega
  rw [ha',zero_mul]

private theorem width_eval (d : ℕ) (q : Bracket Bool) : Width (q.eval (quad d)) q.degree := by
  induction q with
  | gen a => exact band a
  | comm x y hx hy =>
    intro i j h
    rw [Bracket.degree]
    rw [Bracket.eval,Matrix.sub_apply] at h
    by_cases he : (x.eval (quad d) * y.eval (quad d)) i j = 0
    · rw [he,zero_sub] at h
      rw [Nat.add_comm x.degree y.degree]
      exact width_mul hy hx i j (neg_ne_zero.mp h)
    exact width_mul hx hy i j he

private theorem commute_at {A B : Mat (Level d)} {m n : ℕ} {c : ℂ}
    (ha : ∀ i j : Level d, j.val + m ≤ d → A i j = c * (1 : Mat (Level d)) i j)
    (hb : Width B n) (i j : Level d) (h : j.val + (m+n) ≤ d) :
    (A*B) i j = (B*A) i j := by
  have h₁ : (A*B) i j = c * ((1 : Mat (Level d))*B) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : B k j = 0
    · simp [hk]
    have := hb k j hk
    rw [ha i k (by omega),mul_assoc]
  have h₂ : (B*A) i j = c * (B*(1 : Mat (Level d))) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha k j (by omega),mul_left_comm]
  rw [h₁,h₂,one_mul,mul_one]

theorem scalar_column (q : Bracket Bool) (hq : 2 ≤ q.degree) (i j : Level d)
    (h : j.val + q.degree ≤ d) :
    q.eval (quad d) i j = signal q * (1 : Mat (Level d)) i j := by
  induction q generalizing i j with
  | gen a => simp [Bracket.degree] at hq
  | comm x y hx hy =>
    rw [Bracket.eval,Matrix.sub_apply]
    by_cases hd : (Bracket.comm x y).degree = 2
    · obtain ⟨a,b,he⟩ := degree_two _ hd
      cases he
      rw [← Matrix.sub_apply,Bracket.eval,Bracket.eval,quad_comm,smul_apply,
        smul_eq_mul,local_commutator i j (by omega),signal_charge]
    rw [signal,canonical_other _ hd,Matrix.zero_apply,zero_mul,sub_eq_zero]
    have px := x.positive
    have py := y.positive
    rw [Bracket.degree] at h hd
    by_cases h₁ : 2 ≤ x.degree
    · exact commute_at (hx h₁) (width_eval _ y) i j h
    exact (commute_at (hy (by omega)) (width_eval _ x) i j (by omega)).symm

theorem vacuum_bracket (q : Bracket Bool) (hq : q.degree ≤ d) :
    q.eval (quad d) 0 0 = signal q := by
  cases q with
  | gen a =>
    rw [Bracket.eval,vacuum_zero,signal,canonical_other _ (by simp [Bracket.degree])]
    rfl
  | comm x y =>
    have h₂ : 2 ≤ (Bracket.comm x y).degree := by
      rw [Bracket.degree]
      exact Nat.add_le_add x.positive y.positive
    rw [scalar_column _ h₂ _ _ (by simpa using hq),Matrix.one_apply_eq,mul_one]

#print axioms signal
#print axioms canonical_scalar
#print axioms signal_charge
#print axioms scalar_column
#print axioms vacuum_bracket
end Oscillator
end ADM.Quantum.LieCompress
