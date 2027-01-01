import HalfMomentsBlocks
import HJTensorNorm

/-!
# Positivity forces both Stieltjes inequalities

For a fixed variance polynomial, different orthogonal directions
give identical diagonal matrix elements. Every off-diagonal entry
equals the variance square of interest. Arbitrarily large finite sums
recover its sign without any topology on the state space.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace Polynomial Variance
open scoped ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1200000

def Nonnegative (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

def Positive (ℓ : P →ₗ[ℂ] ℂ) : Prop := ∀ p, Nonnegative (ℓ (adj p*p))

def square (q : ℂ[X]) := q.map (starRingEnd ℂ) * q

def Stieltjes (r : ℂ[X] →ₗ[ℂ] ℂ) : Prop :=
  ∀ q, Nonnegative (r (square q)) ∧ Nonnegative (r (X * square q))

private theorem force_sign (a b : ℂ)
    (h : ∀ n : ℕ, Nonnegative (((n:ℂ)+1)*(a+(n:ℂ)*b))) : Nonnegative b := by
  have ha : a.im = 0 := by simpa using (h 0).1
  constructor
  · have h1 := (h 1).1
    simp [Complex.mul_im,ha] at h1
    linarith
  · by_contra! hn
    obtain ⟨n,ht⟩ := exists_nat_gt (a.re / -b.re)
    have hu := (div_lt_iff₀ (neg_pos.mpr hn)).mp ht
    have hneg : a.re + (n:ℝ)*b.re < 0 := by linarith
    have hpos := (h n).2
    simp [Complex.mul_re] at hpos
    exact (not_lt.mpr hpos) (mul_neg_of_pos_of_neg (by positivity) hneg)

theorem Positive.off_diagonal {ℓ : P →ₗ[ℂ] ℂ} (H : Positive ℓ) (v : ℕ → P) (a b : ℂ)
    (h : ∀ i j, ℓ (adj (v i) * v j) = if i = j then a else b) : Nonnegative b := by
  apply force_sign a b
  intro n
  have he (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ∑ j ∈ Finset.range (n+1), ℓ (adj (v i) * v j) = a+(n:ℂ)*b := by
    have e (j : ℕ) : ℓ (adj (v i) * v j) = (if i = j then a-b else 0) + b := by
      rw [h]
      split <;> simp
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hi,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  have hx := H (∑ i ∈ Finset.range (n+1),v i)
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum] at hx
  rw [Finset.sum_comm,Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hx
  exact hx

/-- An explicit countably infinite orthonormal family in the smooth test algebra. -/
def axis (n : ℕ) := Real.sqrt 2 • HJ.mode (n+1)

theorem axis_unit (n : ℕ) : B (axis n) (axis n) = 1 := by
  have h : avg (axis n * axis n) = 1 := by
    rw [axis,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,HJ.mode_square_avg (by omega),
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [B,h,Complex.ofReal_one]

theorem axis_orth {n m : ℕ} (h : n ≠ m) : B (axis n) (axis m) = 0 := by
  rw [B,axis,axis,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    HJ.mode_cross_avg (by omega),smul_zero,smul_zero,Complex.ofReal_zero]

private def weighted (shift : Bool) (p : P) := if shift then field (axis 0)*p else p
private def marked (shift : Bool) (q : ℂ[X]) := if shift then X*q else q

private theorem marked_pair (shift : Bool) (p q : ℂ[X]) (i j : ℕ) :
    poly (adj (weighted shift (probeAt (axis (i+1)) p)) * weighted shift (probeAt (axis (j+1)) q)) =
      marked shift (poly (probeAt (axis (i+1)) (p.map (starRingEnd ℂ)) * probeAt (axis (j+1)) q)) := by
  cases shift with
  | false => simp only [weighted,marked,Bool.false_eq_true,if_false,adj_probeAt]
  | true =>
    simp only [weighted,marked,ite_true,adj_mul,adj_field,adj_probeAt]
    have e (a b : P) : field (axis 0) * a * (field (axis 0) * b) = field (axis 0)^2 * (a*b) := by ring
    rw [e]
    have h := poly_power_mul (axis_unit 0)
      (p := probeAt (axis (i+1)) (p.map (starRingEnd ℂ)) * probeAt (axis (j+1)) q)
      (by rw [d_mul,d_probe_orth (axis_orth (by omega)),d_probe_orth (axis_orth (by omega)),
        zero_mul,mul_zero,zero_add]) 1
    simpa [pairings] using h

theorem stieltjes_of_positive {r : ℂ[X] →ₗ[ℂ] ℂ} (H : Positive (r.comp poly)) :
    Stieltjes r := by
  intro p
  have h (shift : Bool) : Nonnegative (r (marked shift (square p))) := by
    apply H.off_diagonal (fun i => weighted shift (probeAt (axis (i+1)) p))
      (r (marked shift (poly (unitLift (p.map (starRingEnd ℂ)) * unitLift p))))
    intro i j
    rw [LinearMap.comp_apply,marked_pair]
    split
    · next e => subst j; rw [poly_diagonal (axis_unit _)]
    · next e =>
      rw [poly_independent (axis_unit _) (axis_unit _) (axis_orth (by omega)),square]
  exact ⟨h false,h true⟩

#print axioms Positive.off_diagonal
#print axioms axis_orth
#print axioms stieltjes_of_positive
end ADM.Quantum.HalfFock.Moments
