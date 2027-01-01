import GravInsertionDual

/-! # Clear the inverse dilation of finite Gaussian weights by powers of the variance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

theorem flip (p : P) : expect (rescale (-1) p) = expect p := by
  have e : rescale 1 p = p :=
    HalfFock.ext fun h => by rw [rescale_val,one_smul]
  rw [← moment_apply,← poly_eval,Complex.ofReal_neg,neg_sq,poly_eval,moment_apply,e]

theorem backward (a : ℝ) (p : P) : rescale (-1) (rescale (-a) p) = rescale a p := by
  apply HalfFock.ext
  intro h
  rw [rescale_val,rescale_val,rescale_val,smul_smul,neg_mul_neg,mul_one]

def homogeneous (n : ℕ) (p : P) := ∀ a : ℝ, rescale a p = (a:ℂ)^n • p

theorem homogeneous.field_mul {n : ℕ} {p : P} (h : homogeneous n p) (f : R) :
    homogeneous (n+1) (p * field f) := by
  intro a
  rw [map_mul,h,rescale_field,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ]

theorem homogeneous.parity {n : ℕ} {b : P} (h : homogeneous n b) (p : P) (a : ℝ) :
    row b (rescale (-a) p) = (-1:ℂ)^n * row b (rescale a p) := by
  rw [row_apply,← flip,map_mul,h,backward,Complex.ofReal_neg,Complex.ofReal_one,
    smul_mul_assoc,map_smul,smul_eq_mul,row_apply]

/-- The even part of a coefficient at variance one, acting on dilated
inputs. A power of the variance clears its inverse scaling. -/
def Cleared (S : Finset P) (b : P) (n : ℕ) : Prop :=
  ∃ c : P, ∀ p ∈ S, ∀ a : ℝ, moment a (c*p) = ((a:ℂ)^2)^n *
    ((row b (rescale a p) + row b (rescale (-a) p))/2)

variable {S : Finset P} {b c : P} {n m : ℕ}

theorem homogeneous.clear (h : homogeneous n b) (S : Finset P) :
    ∃ k, Cleared S b k := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · refine ⟨k,b,fun p _ a => ?_⟩
    have e : (-1:ℂ)^(k+k) = 1 := (show Even (k+k) from ⟨k,rfl⟩).neg_one_pow
    rw [h.parity,e,one_mul,← pow_mul,moment_apply,
      map_mul,h,smul_mul_assoc,map_smul,smul_eq_mul,row_apply,← two_mul k]
    ring
  · refine ⟨0,0,fun p _ a => ?_⟩
    have e : (-1:ℂ)^(2*k+1) = -1 := (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow
    rw [h.parity,e,neg_one_mul,add_neg_cancel,
      zero_mul,map_zero,zero_div,mul_zero]

theorem Cleared.raise (h : Cleared S b n) (k : ℕ) : Cleared S b (n+k) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨u,hu⟩ := auxiliary S c (X^k)
  refine ⟨u,fun p hp a => ?_⟩
  rw [← poly_eval,hu p hp,eval_mul,eval_pow,eval_X,poly_eval,hc p hp a,pow_add]
  ring

theorem Cleared.add (h : Cleared S b n) (k : Cleared S c m) : Cleared S (b+c) (n+m) := by
  have km := k.raise n
  rw [Nat.add_comm] at km
  obtain ⟨x,hx⟩ := h.raise m
  obtain ⟨y,hy⟩ := km
  refine ⟨x+y,fun p hp a => ?_⟩
  rw [add_mul,map_add,hx p hp a,hy p hp a]
  simp only [row_apply,add_mul,map_add]
  ring

theorem clear (S : Finset P) (b : P) : ∃ k, Cleared S b k := by
  suffices h : ∀ n q, homogeneous n q → ∃ k, Cleared S (q*b) k by
    simpa only [one_mul] using h 0 1 (fun a => by rw [map_one,pow_zero,one_smul])
  induction b using polys_induction with
  | constant z =>
    intro n q h
    apply homogeneous.clear (n:=n)
    intro a
    rw [map_mul,h,rescale_lit,smul_mul_assoc]
  | add x y hx hy =>
    intro n q h
    obtain ⟨_,dx⟩ := hx n q h
    obtain ⟨_,dy⟩ := hy n q h
    rw [mul_add]
    exact ⟨_,dx.add dy⟩
  | step f p hp =>
    intro n q h
    rw [← mul_assoc]
    exact hp _ _ (h.field_mul f)
#print axioms flip
#print axioms backward
#print axioms homogeneous.field_mul
#print axioms homogeneous.parity
#print axioms homogeneous.clear
#print axioms Cleared.raise
#print axioms Cleared.add
#print axioms clear
end ADM.Quantum.HalfFock.Insertion
