import GravInsertionMultiplier

/-! # A hard cap on every member of an approximating sequence -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

open Weight

variable (u : Interaction) (r : Critical u)

theorem multiply_start (b : Test u) : multiply u b (start _) = b := by
  apply OrderTest.ext
  intro z
  change b.val.val z * HJ.seed.val z = b.val.val z
  rw [HJ.seed_apply,mul_one]

theorem multiply_scaled (a : ℂ) (b p : Test u) :
    multiply u (a • b) p = a • multiply u b p := by
  apply OrderTest.ext
  intro z
  change (a * b.val.val z) * p.val.val z = a * (b.val.val z * p.val.val z)
  exact mul_assoc _ _ _

theorem budget_scaled (a : ℝ) (b : Test u) :
    budget u r ((a:ℂ) • b) = a^2 * budget u r b := by
  have e : OrderTest.square ((a:ℂ) • b) = ((a^2 : ℝ) : ℂ) • OrderTest.square b := by
    apply OrderTest.ext
    intro z
    rw [OrderTest.square_val]
    change ((‖(a:ℂ) * b.val.val z‖^2 : ℝ) : ℂ) =
      ((a^2 : ℝ) : ℂ) * (OrderTest.square b).val.val z
    rw [OrderTest.square_val,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Complex.ofReal_mul]
  rw [budget,budget,e,map_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem budget_zero : budget u r 0 = 0 := by
  simpa only [Complex.ofReal_zero,zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
    budget_scaled u r 0 0

variable {u r} {V : Bivariate → Space} {ι : Type*} {l : Filter ι} [l.NeBot]
  {c : ι → Test u} {B : ℝ}

theorem Incoming.cap (h : Incoming u r l c V)
    (hB : ∃ᶠ i in l, budget u r (c i) ≤ B) :
    Diagonal V ∧ ‖V 1‖^2 ≤ B := by
  have hs := h (start _)
  simp only [universal_unit,multiply_start] at hs
  exact ⟨h.diagonal hB,hs.bound (hB.mono fun i hi => (budget_lower u r (c i)).trans hi)⟩

theorem Incoming.lower (h : Incoming u r l c V) (hb : B < ‖V 1‖^2) :
    ∀ᶠ i in l, B < budget u r (c i) := by
  by_contra he
  exact hb.not_ge (h.cap ((not_eventually.mp he).mono fun _ k => le_of_not_gt k)).2

theorem Diagonal.zero (h : Diagonal V) (hz : V 1 = 0) (p : Bivariate) : V p = 0 := by
  apply Lp.ext
  filter_upwards [h p,Lp.coeFn_zero Weighted 2 μ] with t a b
  rw [hz,b] at a
  rw [b]
  apply Lp.ext
  filter_upwards [a,Lp.coeFn_zero ℂ 2 μ] with w d e
  rw [d,Pi.zero_apply,e,Pi.zero_apply,zero_mul]

private theorem shrink_le {M : ℝ} (hM : 0 < M) (b : ℝ) :
    (M / (M+|b-M|))^2 * b ≤ M := by
  let a := M/(M+|b-M|)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one (by positivity : 0 < M+|b-M|)).mpr
    (le_add_of_nonneg_right (abs_nonneg _))
  have k : a * b ≤ M := by
    calc
      _ ≤ a * (M + |b-M|) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b-M)]) ha
      _ = M := div_mul_cancel₀ _ (by positivity)
  change a^2 * b ≤ M
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left k ha).trans (mul_le_of_le_one_left hM.le hb)

/-- The optimal asymptotic budget is also a feasible cap at every finite stage. -/
theorem Diagonal.capped (u : Interaction) (r : Critical u) (h : Diagonal V) :
    ∃ (p : ℕ → Bivariate) (n : ℕ → ℕ), (∀ i, i < n i) ∧
      (∀ i, budget u r (empirical u (n i) (p i)) ≤ ‖V 1‖^2) ∧
      (∀ b : Test u, Tendsto (fun i => packet u r (multiply u (empirical u (n i) (p i)) b))
        atTop (𝓝 (V (universal u r b)))) ∧
      Tendsto (fun i => budget u r (empirical u (n i) (p i))) atTop (𝓝 (‖V 1‖^2)) := by
  by_cases hz : V 1 = 0
  · refine ⟨fun _ => 0,fun i => i+1,Nat.lt_succ_self,?_,?_,?_⟩
    · simp [budget_zero]
    · intro b
      have e : multiply u 0 b = 0 := by simpa using multiply_scaled u 0 0 b
      simp only [map_zero,e,h.zero hz]
      exact tendsto_const_nhds
    · simp only [map_zero,budget_zero,hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact tendsto_const_nhds
  obtain ⟨p,n,hn,hp,hc⟩ := h.optimal_sequence u r
  let M := ‖V 1‖^2
  have hM : 0 < M := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let a (i : ℕ) := M / (M + |budget u r (empirical u (n i) (p i)) - M|)
  have ha : Tendsto a atTop (𝓝 1) := by
    have e := ((hc.sub_const M).abs).const_add M
    rw [show ‖V 1‖^2 = M from rfl,sub_self,abs_zero,add_zero] at e
    simpa only [div_self hM.ne'] using
      (tendsto_const_nhds (x:=M)).div e hM.ne'
  refine ⟨fun i => (a i:ℂ) • p i,n,hn,?_,?_,?_⟩
  · intro i
    rw [map_smul,budget_scaled]
    exact shrink_le hM _
  · intro b
    simp only [map_smul,multiply_scaled]
    simpa only [Complex.ofReal_one,one_smul] using ha.ofReal.smul (hp b)
  · simp only [map_smul,budget_scaled]
    simpa only [one_pow,one_mul] using (ha.pow 2).mul hc

#print axioms Incoming.cap
#print axioms Incoming.lower
#print axioms Diagonal.capped
end ADM.Quantum.GravJoint.Local
