import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RetainedRecord

/-- P is the sector projection, D the sampling region, C the sampled yes
    event. A stable truthful binary projection M acts like a sharp decision
    even after restricting to the sector. The scalar sampling weight is
    represented abstractly by s, and fixed by the compression identity. -/
theorem compressed {A : Type*} [Ring A] (P D C M s : A)
    (idP : P * P = P) (idM : M * M = M)
    (sample : P * D * P = s * P) (stable : M * P = P * M)
    (truth : C * P = D * M * P) :
    P * C * P = s * (P * M) ∧ (P * M) * (P * M) = P * M := by
  constructor
  · calc
      _ = P * (C * P) := mul_assoc _ _ _
      _ = P * D * P * M := by rw [truth, mul_assoc D M P, stable]; simp only [mul_assoc]
      _ = _ := by rw [sample, mul_assoc]
  · calc
      _ = P * (M * P) * M := by simp only [mul_assoc]
      _ = _ := by rw [stable, ← mul_assoc, idP, mul_assoc, idM]

/-- With arbitrary state-dependent sampling, a stable true report must
    separate the supports of the two compressed events. -/
theorem orthogonal {A : Type*} [Ring A] (P C W M : A)
    (stable : P * M = M * P) (yes : C * M = C) (no : M * W = 0) :
    P * C * P * (P * W * P) = 0 := by
  calc
    _ = P * (C * M) * P * (P * W * P) := by rw [yes]
    _ = P * C * (M * P) * P * W * P := by simp only [mul_assoc]
    _ = P * C * P * (M * P) * W * P := by
      conv => lhs; rw [← stable]
      simp only [mul_assoc]
    _ = P * C * P * P * (M * W) * P := by
      conv => lhs; rw [← stable]
      simp only [mul_assoc]
    _ = 0 := by rw [no]; simp

/-- On any input w a commuting decision within the sampled region consists
    of true positives and false positives, while the remainder is unseen. -/
theorem splitBound (yes fp fn off mass p e : ℝ)
    (hf : 0 ≤ fp) (hn : 0 ≤ fn) (ho : 0 ≤ off) (ho' : off ≤ (1-p)*mass)
    (err : fp+fn ≤ p*e*mass) :
    yes-p*e*mass ≤ yes-fn+fp+off ∧
    yes-fn+fp+off ≤ yes+p*e*mass+(1-p)*mass := by
  constructor <;> linarith

/-- Applied to ordered eigenvalues. t is the compressed yes probability,
    v that of the record. d is the distance of t to the nearest pole. -/
theorem spectralCost (p e t v d : ℝ)
    (hp : 0 ≤ p) (hl : d ≤ t) (hr : d ≤ 1-t)
    (lo : p*(t-e) ≤ v) (hi : v ≤ 1-p+p*(t+e)) :
    (p*(d-e))*(1-p*(d-e)) ≤ v*(1-v) := by
  have h : 0 ≤ v-p*(d-e) := by nlinarith
  have k : 0 ≤ 1-v-p*(d-e) := by nlinarith
  nlinarith only [mul_nonneg h k]

theorem attainYes (p t e : ℝ) :
    let v := (1-p)+p*(t+e)
    v*(1-v) = p*(1-t-e)*(1-p*(1-t-e)) := by
  dsimp
  ring

theorem attainNo (p t e : ℝ) :
    let v := p*(t-e)
    v*(1-v) = p*(t-e)*(1-p*(t-e)) := by rfl

theorem monotone (a b : ℝ) (h : a ≤ b) (small : b ≤ 1/2) :
    a*(1-a) ≤ b*(1-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-a-b by linarith)]

theorem costZero (b : ℝ) (small : b ≤ 1/2) (nonneg : 0 ≤ b)
    (z : b*(1-b) ≤ 0) : b = 0 := by nlinarith

/-- The unread projective test splits a vector into two orthogonal branches.
    Each has the same outside amplitude up to a sign. -/
theorem unread (mass v : ℝ) :
    mass-v^2*mass-((1-v)^2)*mass = 2*v*(1-v)*mass := by ring

theorem exactPrice :
    (2:ℝ) * (229/825*(1-225/229)) * (1-229/825*(1-225/229)) =
    6568/680625 := by norm_num

#print axioms compressed
#print axioms orthogonal
#print axioms splitBound
#print axioms spectralCost
#print axioms attainYes
#print axioms attainNo
#print axioms monotone
#print axioms costZero
#print axioms unread
#print axioms exactPrice
end RetainedRecord
