import JetWardLimitPatchGram

/-!
# Deriving the scalar Ward tests from weak HD tests

At homogeneous degree j the seed only needs testing on words of length
2j. A mixed defect only needs outside length 2j-1 with at least j on
the bra. The proof never takes an unbounded operator through a limit.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {D P Q W Z : OpNet E} {j k l : ℕ} {u : R}

/-- D denotes the skew spatial generator (-i times the physical one).
It need not generate a unitary group, or have any convergence itself. -/
structure Mixed (A : Scheme E) (j : ℕ) (u : R) (D : OpNet E) : Prop where
  skew : ∀ n x y, ⟪D n x,y⟫_ℝ + ⟪x,D n y⟫_ℝ = 0
  initial : Silent A (2*j) (2*j) D
  hd : ∀ f, Silent A (2*j-1) j (comm D (normal A f) - normal A (Stage.rho u f))

def WeakHD (A : Scheme E) (j : ℕ) : Prop := ∀ u, ∃ D, Mixed A j u D

/-- Q is the candidate response of the k-letter expression P. -/
structure Responds (A : Scheme E) (D : OpNet E) (j k : ℕ) (P Q : OpNet E) : Prop where
  degree : Degree A k P
  law : Silent A (2*j-k) j (comm D P - Q)

theorem Mixed.normal (hm : Mixed A j u D) (f : R) :
    Responds A D j 1 (normal A f) (normal A (Stage.rho u f)) :=
  ⟨deg_normal A _,hm.hd _⟩

theorem Responds.sub (hp : Responds A D j k P Q) (hw : Responds A D j k W Z) :
    Responds A D j k (P-W) (Q-Z) := by
  refine ⟨hp.degree.sub hw.degree,?_⟩
  rw [comm_right,sub_sub_sub_comm]
  exact hp.law.sub hw.law

theorem Responds.mul (hp : Responds A D j k P Q) (hw : Responds A D j l W Z)
    (h : k+l ≤ 2*j) : Responds A D j (k+l) (P*W) (Q*W + P*Z) := by
  refine ⟨hp.degree.mul hw.degree,?_⟩
  have e : comm D (P*W) - (Q*W + P*Z) = (comm D P - Q)*W + P*(comm D W - Z) := by
    simp only [comm,mul_sub,sub_mul,mul_assoc]
    abel
  rw [e]
  exact (hp.law.right hw.degree (by omega)).add (hw.law.left hp.degree (by omega))

theorem Responds.commutator (hp : Responds A D j k P Q) (hw : Responds A D j l W Z)
    (h : k+l ≤ 2*j) : Responds A D j (k+l) (comm P W) (comm Q W + comm P Z) := by
  have he := hw.mul hp (by omega)
  rw [Nat.add_comm l k] at he
  have f := (hp.mul hw h).sub he
  rw [show Q*W + P*Z - (Z*P + W*Q) = comm Q W + comm P Z by unfold comm; abel] at f
  exact f

theorem Silent.left_seed (h : Silent A (2*j) (2*j) D) (hp : Degree A j P) :
    Silent A j j (P * D) := by
  induction hp with
  | sub _ _ ih ik => rw [sub_mul]; exact (ih h).sub (ik h)
  | word xs =>
    intro v w hv hw
    have hm := h (xs.reverse++v) w (by rw [List.length_append,List.length_reverse]; omega)
      (by rw [List.length_append,List.length_reverse]; omega)
    simpa only [Pi.mul_apply,Module.End.mul_apply,raw_adj,raw_word] using hm

theorem Responds.error (hp : Responds A D j j P Q) (hm : Mixed A j u D) :
    Silent A j j (D * P - Q) := by
  have e : D * P - Q = comm D P - Q + P * D := by unfold comm; abel
  have hh := hp.law
  rw [show 2*j-j=j by omega] at hh
  rw [e]
  exact hh.add (hm.initial.left_seed hp.degree)

theorem Responds.test (hp : Responds A D j j P Q) (hw : Responds A D j j W Z)
    (hm : Mixed A j u D) :
    Tendsto (fun n => ⟪state A Q n,state A W n⟫_ℝ + ⟪state A P n,state A Z n⟫_ℝ)
      atTop (𝓝 0) := by
  have h₁ := ((hp.error hm).test hw.degree)
  have h₂ := ((hw.error hm).test hp.degree)
  have h₃ : Tendsto (fun n => -(⟪state A W n,state A (D*P-Q) n⟫_ℝ +
      ⟪state A P n,state A (D*W-Z) n⟫_ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero,neg_zero] using (h₁.add h₂).neg
  apply h₃.congr'
  filter_upwards with n
  simp only [state,Pi.sub_apply,Pi.mul_apply,Module.End.mul_apply,
    LinearMap.sub_apply,inner_sub_right]
  rw [← real_inner_comm (W n ((A n).seed)) (D n _),
      ← real_inner_comm (W n ((A n).seed)) (Q n _)]
  linarith [hm.skew n (P n (A n).seed) (W n (A n).seed)]

#print axioms Responds.commutator
#print axioms Responds.test
end ADM.Quantum.JetWard.Regulated
