import TorusCanonicalAutonomousGroup
/-! # A necessary bandwidth cost for a blank nearest-step computer -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {L : ι → ℕ} {G : Book A →L[ℂ] Book A}

def neighbor (m n : ℕ) := m = n ∨ m = n + 1 ∨ n = m + 1

/-- No matrix elements beyond the diagonal and first off-diagonals
of the integer progress register. Fibres may have arbitrary multiplicity. -/
def Serial (L : ι → ℕ) (G : Book A →L[ℂ] Book A) : Prop :=
  ∀ (x : Book A) (i : ι), (∀ j, neighbor (L i) (L j) → x j = 0) → G x i = 0

def dye (A : ι → Type) [∀ i, Fintype (A i)] (z : ι → ℂ) : Book A →L[ℂ] Book A :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun i => Bank (A i))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => z i • PiLp.proj 2 (𝕜:=ℂ) (fun j => Bank (A j)) i))

theorem dye_at (z : ι → ℂ) (x : Book A) (i : ι) : dye A z x i = z i • x i := rfl

theorem dye_unit (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (x : Book A) : ‖dye A z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [dye_at,norm_smul,hz,one_mul]

def counter (A : ι → Type) [∀ i, Fintype (A i)] (L : ι → ℕ) := dye A fun i => (L i : ℂ)

theorem counter_at (x : Book A) (i : ι) : counter A L x i = (L i : ℂ) • x i := rfl

theorem counted (x : Book A) :
    (⟪x, counter A L x⟫_ℂ).re = ∑ i, (L i : ℝ) * ‖x i‖^2 := by
  rw [PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [counter_at,inner_smul_right,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  exact congrArg ((L i:ℝ) * ·) (inner_self_eq_norm_sq (𝕜:=ℂ) (x i))

private theorem cross_rank {m n : ℕ} (h : neighbor m n) :
    Complex.I^m * (-Complex.I)^n - (-Complex.I)^m * Complex.I^n =
      2*Complex.I*((m:ℂ)-(n:ℂ)) := by
  have hi (k : ℕ) : Complex.I^k * (-Complex.I)^k = 1 := by
    rw [← mul_pow,mul_neg,Complex.I_mul_I,neg_neg,one_pow]
  rcases h with h|h|h
  · subst m; ring
  · subst m
    rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one]
    linear_combination 2 * Complex.I * hi n
  subst n
  rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination -2 * Complex.I * hi m

theorem Serial.identity (hg : Serial L G) (x : Book A) :
    (2*Complex.I) • (counter A L (G x) - G (counter A L x)) =
    dye A (fun j => Complex.I ^ L j) (G (dye A (fun j => (-Complex.I) ^ L j) x)) -
      dye A (fun j => (-Complex.I) ^ L j) (G (dye A (fun j => Complex.I ^ L j) x)) := by
  refine PiLp.ext fun i => ?_
  let Y := Complex.I^L i • dye A (fun j => (-Complex.I)^L j) x -
      (-Complex.I)^L i • dye A (fun j => Complex.I^L j) x -
      (2*Complex.I) • ((L i : ℂ) • x - counter A L x)
  have hy : G Y i = 0 := by
    apply hg
    intro j hj
    dsimp only [Y]
    rw [PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,
      PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,dye_at,dye_at,counter_at,
      smul_smul,smul_smul,←sub_smul,←sub_smul,smul_smul,cross_rank hj,sub_self]
  dsimp only [Y] at hy
  simp only [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply] at hy
  rw [PiLp.smul_apply,PiLp.sub_apply,counter_at,PiLp.sub_apply,dye_at,dye_at]
  exact (sub_eq_zero.mp hy).symm

theorem Serial.speed (hg : Serial L G) (x : Book A) :
    ‖counter A L (G x) - G (counter A L x)‖ ≤ ‖G‖ * ‖x‖ := by
  have hp (j : ι) : ‖Complex.I^(L j)‖ = 1 := by simp
  have hn (j : ι) : ‖(-Complex.I)^(L j)‖ = 1 := by simp
  have h := congrArg norm (hg.identity x)
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat] at h
  have hi := le_trans h.le (norm_sub_le _ _)
  rw [dye_unit _ hp,dye_unit _ hn] at hi
  have hu := hi.trans (add_le_add (G.le_opNorm _) (G.le_opNorm _))
  rw [dye_unit _ hp,dye_unit _ hn] at hu
  linarith

#print axioms dye_at
#print axioms dye_unit
#print axioms counter_at
#print axioms counted
#print axioms Serial.identity
#print axioms Serial.speed

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
