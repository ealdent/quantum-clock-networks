import HalfMomentsBlocks

/-! # Finite differences of the scalar Gaussian probe moments

For a fixed smooth unit direction, applying one difference replaces
a power of the variance by the next normalized field power.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 234000
set_option synthInstance.maxSize 2420

/-- The r-th difference with respect to the polynomial variance multiplier.
The initial row consists of the actual one-coordinate probe moments. -/
def jetRow (f : R) : ℕ → ℕ → P → ℂ[X]
  | 0, k, b => poly (probeAt f (X^k) * b)
  | r+1, k, b => jetRow f r (k+1) b - X * jetRow f r k b

variable {f : R}

theorem first_step (hf : B f f = 1) (k : ℕ) (b : P) :
    C ((↑(2*k : ℕ):ℂ)+1) * jetRow f 1 k b =
      X * jetRow f 0 k (field f * d f b) := by
  let A := (↑(2*k:ℕ):ℂ)+1
  have hn : A ≠ 0 := by unfold A; exact_mod_cast Nat.succ_ne_zero (2*k)
  have lhs : C A * jetRow f 0 (k+1) b =
      (pairings k)⁻¹ • poly (field f ^ (2*k+2) * b) := by
    rw [jetRow,probeAt_power,smul_mul_assoc,map_smul,C_mul',smul_smul,
      pairings,Nat.mul_succ]
    have e : A * (A * pairings k)⁻¹ = (pairings k)⁻¹ := by
      rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    rw [e]
  have d' : poly (field f ^ (2*k+2) * b) =
      X * (A • poly (field f ^ (2*k) * b) + poly (field f ^ (2*k) * (field f * d f b))) := by
    rw [pow_succ' _ (2*k+1),mul_assoc,poly_step,d_mul,power _ (d_mul f),d_field,hf,
      lit_one,one_mul,smul_mul_assoc,map_add,map_smul,pow_succ _ (2*k),mul_assoc]
  rw [show jetRow f 1 k b = jetRow f 0 (k+1) b - X * jetRow f 0 k b from rfl,mul_sub,lhs,d']
  simp only [jetRow,probeAt_power,smul_mul_assoc,map_smul,← C_mul']
  dsimp only [A]
  ring

/-- Euler recurrence for every order, with the shifting index retained. -/
theorem jet_step (hf : B f f = 1) (r k : ℕ) (b : P) :
    C ((↑(2*(k+r) : ℕ):ℂ)+1) * jetRow f (r+1) k b =
      X * (jetRow f r k (field f * d f b) - C (↑(2*r : ℕ):ℂ) * jetRow f r k b) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero,Nat.mul_zero,Nat.cast_zero,map_zero,zero_mul,sub_zero]
    exact first_step hf k b
  | succ r ih =>
    have p := ih (k+1)
    have q := ih k
    simp only [jetRow] at p q ⊢
    push_cast at p q ⊢
    simp only [map_add,map_mul,map_ofNat,map_one] at p q ⊢
    linear_combination p - X * q

theorem derivative_euler (hf : B f f = 1) (n : ℕ) (b : P) :
    (d f ^ n) (field f * d f b) =
      field f * (d f ^ (n+1)) b + (n:ℂ) • (d f ^ n) b := by
  induction n with
  | zero =>
    rw [pow_zero,pow_one,Module.End.one_apply,Module.End.one_apply,Nat.cast_zero,
      zero_smul,add_zero]
  | succ n ih =>
    rw [pow_succ' _ (n+1),pow_succ' _ n,Module.End.mul_apply,ih,map_add,d_step,hf,
      one_smul,map_smul,Nat.cast_succ,add_smul,one_smul]
    simp only [pow_succ' (d f) n,Module.End.mul_apply]
    abel

#print axioms first_step
#print axioms jet_step
#print axioms derivative_euler
end ADM.Quantum.HalfFock.Insertion
