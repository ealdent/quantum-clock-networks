import LatticeExactBase

/-! A residual-halving lift for the constraint equations. Bounds need
only be predicates, so different Fourier presentations of the same
field need not be identified with a single preferred norm. -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open Filter Finset
open scoped Topology

variable {E G : Type} [AddCommGroup E] [AddCommGroup G]

/-- Starting at zero, correct each residual through the additive map L.
The corrections have bounds M·2⁻ⁿ. Their sum stays in the prescribed
ball and the limit is tested directly via the nonlinear remainder. -/
theorem solve (A : E → ℝ → Prop) (B : G → ℝ → Prop) (L : E →+ G) (F : E → G)
    (C M K : ℝ) (hc : 0 < C) (hm : 0 < M) (hk : 0 ≤ K)
    (az : A 0 0)
    (aa : ∀ {x y a b}, A x a → A y b → A (x+y) (a+b))
    (am : ∀ {x a b}, A x a → a ≤ b → A x b)
    (asum : ∀ (X : ℕ → E), (∀ n, A (X n) (M*(1/2:ℝ)^n)) →
      ∃ z, A z (2*M) ∧ ∀ n, A (z - ∑ i ∈ Finset.range n, X i) (2*M*(1/2:ℝ)^n))
    (ba : ∀ {x y a b}, B x a → B y b → B (x+y) (a+b))
    (bm : ∀ {x a b}, B x a → a ≤ b → B x b)
    (bsep : ∀ {x}, (∀ ε : ℝ, 0 < ε → B x ε) → x = 0)
    (lin : ∀ {x a}, A x a → B (L x) (K*a))
    (lift : ∀ {y b}, 0 ≤ b → B y b → ∃ x, A x (C*b) ∧ L x = -y)
    (base : B (F 0) (M/C))
    (lip : ∀ {x d a}, A x (2*M) → 0 ≤ a → a ≤ 2*M → A d a →
      B (F (x+d) - F x - L d) (a/(2*C))) :
    ∃ z, A z (2*M) ∧ F z = 0 := by
  let r := fun n : ℕ => M*(1/2:ℝ)^n
  have rp (n : ℕ) : 0 < r n := by unfold r; positivity
  have rm (n : ℕ) : r n ≤ M :=
    mul_le_of_le_one_right hm.le (pow_le_one₀ (by norm_num) (by norm_num))
  let Stage := fun n => {x : E // A x (2*M-2*r n) ∧ B (F x) (r n/C)}
  let zero : Stage 0 := ⟨0,by simpa [r] using az,by simpa [r] using base⟩
  have ball (n : ℕ) (u : Stage n) : A u.val (2*M) :=
    am u.property.1 (sub_le_self _ (by have := rp n; positivity))
  have next (n : ℕ) (u : Stage n) : ∃ v : Stage (n+1), A (v.val-u.val) (r n) := by
    obtain ⟨d,hd,he⟩ := lift (div_nonneg (rp n).le hc.le) u.property.2
    rw [mul_div_cancel₀ _ hc.ne'] at hd
    have hn : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
    have a := aa u.property.1 hd
    have b := lip (ball n u) (rp n).le (by linarith [rm n]) hd
    rw [he,sub_neg_eq_add,sub_add_cancel] at b
    refine ⟨⟨u.val+d,am a ?_,bm b ?_⟩,?_⟩
    · rw [hn]; linarith
    · rw [hn]; exact le_of_eq (by ring)
    · change A (u.val+d-u.val) (r n)
      rwa [add_sub_cancel_left]
  let u : (n : ℕ) → Stage n :=
    Nat.rec (motive := Stage) zero (fun n v => (next n v).choose)
  let X := fun n => (u (n+1)).val - (u n).val
  have dx (n : ℕ) : A (X n) (r n) := (next n (u n)).choose_spec
  have telescope (n : ℕ) : ∑ i ∈ range n, X i = (u n).val := by
    induction n with
    | zero => rw [sum_range_zero]; rfl
    | succ n ih => rw [sum_range_succ,ih]; exact add_sub_cancel _ _
  obtain ⟨z,hz,tail⟩ := asum X dx
  refine ⟨z,hz,bsep ?_⟩
  intro ε hε
  let D := 2*M/C + K*(2*M)
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (div_pos hε dp))).exists
  have ht := tail n
  rw [telescope, mul_assoc] at ht
  have w := lip (ball n (u n)) (mul_nonneg (by norm_num) (rp n).le)
    (mul_le_mul_of_nonneg_left (rm n) (by norm_num)) ht
  have e := ba (ba w (lin ht)) (u n).property.2
  rw [sub_add_cancel,sub_add_cancel,add_sub_cancel] at e
  apply bm e
  calc
    _ = (1/2:ℝ)^n * D := by unfold r D; ring
    _ ≤ ε := ((lt_div_iff₀ dp).mp hn).le

#print axioms solve
end ADM.Quantum.LatticeExact
