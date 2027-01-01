import SliceWeylGibbs
import SliceWeylWitness

/-! # Arbitrarily sparse neutral windows at any fixed additive energy allowance -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open Finset Filter WaveSharp
open Scalar (omega)
open scoped Topology
set_option maxHeartbeats 500000

def allBelow (B : ℝ) : Finset Occ := (Low.finite B).toFinset

def neutralBelow (B : ℝ) : Finset Occ :=
  (allBelow B).filter fun μ => charge μ = 0

@[simp] theorem mem_allBelow {B : ℝ} {μ : Occ} :
    μ ∈ allBelow B ↔ ¬HasZero μ ∧ total μ ≤ B :=
  (Low.finite B).mem_toFinset

@[simp] theorem mem_neutralBelow {B : ℝ} {μ : Occ} :
    μ ∈ neutralBelow B ↔ (¬HasZero μ ∧ total μ ≤ B) ∧ charge μ = 0 := by
  rw [neutralBelow,mem_filter,mem_allBelow]

private def copy (j : ℕ) (μ : Occ) :=
  Multiset.replicate j (code (unitWave 0,0)) + μ

private theorem copy_spec {μ : Occ} (hμ : ¬HasZero μ) (j : ℕ) :
    ¬HasZero (copy j μ) ∧ total (copy j μ) = total μ + j ∧
      charge (copy j μ) 0 = charge μ 0 + (j : ℤ) := by
  induction j with
  | zero => simpa [copy] using hμ
  | succ j ih =>
    rw [show copy (j+1) μ = code (unitWave 0,0) ::ₘ copy j μ by
      rw [copy,Multiset.replicate_succ,Multiset.cons_add]; rfl]
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,hk,h₀⟩
      rcases Multiset.mem_cons.mp hk with rfl|hk
      · rw [Equiv.symm_apply_apply] at h₀
        exact unitWave_ne _ h₀
      · exact ih.1 ⟨_,hk,h₀⟩
    · rw [total_cons,Equiv.symm_apply_apply,unitWave_freq,ih.2.1,Nat.cast_succ]
      ring
    · rw [charge_cons,Equiv.symm_apply_apply,Pi.add_apply,ih.2.2,Nat.cast_succ]
      simp only [unitWave,if_true]
      ring

/-- The first total momentum component recovers the copy index, even when
the original neutral occupation already contains the chosen unit mode. -/
theorem copies (B : ℝ) (N : ℕ) :
    N * (neutralBelow B).card ≤ (allBelow (B+N)).card := by
  let f (p : ℕ × Occ) := copy p.1 p.2
  suffices h : ((range N) ×ˢ neutralBelow B).card ≤ (allBelow (B+N)).card by
    simpa only [card_product,card_range] using h
  apply card_le_card_of_injOn f
  · rintro ⟨j,μ⟩ h
    obtain ⟨hj,hμ⟩ := mem_product.mp h
    obtain ⟨⟨hz,he⟩,_⟩ := mem_neutralBelow.mp hμ
    have hi := copy_spec hz j
    exact mem_allBelow.mpr ⟨hi.1,hi.2.1.le.trans
      (add_le_add he (Nat.cast_le.mpr (mem_range.mp hj).le))⟩
  · rintro ⟨j,μ⟩ hμ ⟨k,ν⟩ hν h
    obtain ⟨⟨hz,_⟩,hc⟩ := mem_neutralBelow.mp (mem_product.mp hμ).2
    obtain ⟨⟨hz',_⟩,hc'⟩ := mem_neutralBelow.mp (mem_product.mp hν).2
    change copy j μ = copy k ν at h
    have he := congrArg (fun v => charge v 0) h
    change charge (copy j μ) 0 = charge (copy k ν) 0 at he
    rw [(copy_spec hz j).2.2,(copy_spec hz' k).2.2,hc,hc'] at he
    have hj : j = k := Nat.cast_injective (add_left_cancel he)
    subst k
    exact Prod.ext rfl (add_left_cancel h)

/-- A positive thermal trace bounds every exponentially discounted count. -/
theorem discounted {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ B : ℝ, ((allBelow B).card : ℝ) * Real.exp (-s*B) ≤ C := by
  obtain ⟨C,hC⟩ := bounded hs
  refine ⟨C,fun B => le_trans ?_ (hC (allBelow B) (fun _ hm => (mem_allBelow.mp hm).1))⟩
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hm => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (mem_allBelow.mp hm).2 (neg_nonpos.mpr hs.le))

/-- A bounded positive function cannot double on every step of a half-line. -/
private theorem step {m : ℝ → ℝ} {L D C : ℝ} (hp : 0 < m L)
    (hd : 0 ≤ D) (hb : ∀ x, m x ≤ C) :
    ∃ B ≥ L, m (B+D) < 2 * m B := by
  by_contra! h
  have grow (n : ℕ) : ∃ B ≥ L, ((n:ℝ)+1) * m L ≤ m B := by
    induction n with
    | zero => exact ⟨L,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨B,hL,hB⟩ := ih
      refine ⟨B+D,hL.trans (le_add_of_nonneg_right hd),le_trans ?_ (h B hL)⟩
      rw [Nat.cast_succ]
      nlinarith only [hB,mul_nonneg (Nat.cast_nonneg n) hp.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (C / m L)
  obtain ⟨B,_,hB⟩ := grow n
  linarith only [hp,(div_lt_iff₀ hp).mp hn,hB,hb B]

/-- Scarcity occurs at arbitrarily high cutoffs. The energy allowance can
have either sign and can be chosen independently of the requested fraction. -/
theorem scarce_above (M L : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ B ≥ L, ((neutralBelow (B+M)).card : ℝ) < d * ((allBelow B).card : ℝ) := by
  obtain ⟨N,hn⟩ := exists_nat_gt (max (4/d) (-M))
  have hnd : 4 < (N:ℝ)*d := (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < (N:ℝ) := lt_trans (by positivity : 0 < 4/d)
    ((le_max_left _ _).trans_lt hn)
  have hD : 0 < M + (N:ℝ) := by linarith only [(le_max_right _ _).trans_lt hn]
  let s := Real.log 2 / (M + (N:ℝ))
  have hs : 0 < s := div_pos (Real.log_pos (by norm_num)) hD
  have he : Real.exp (-s * (M+(N:ℝ))) = (2:ℝ)⁻¹ := by
    rw [neg_mul,Real.exp_neg,show s * (M+(N:ℝ)) = Real.log 2 from
      div_mul_cancel₀ _ hD.ne',Real.exp_log (by norm_num)]
  obtain ⟨C,hC⟩ := discounted hs
  have hv : (0 : Occ) ∈ allBelow (max L 0) := by
    rw [mem_allBelow]
    exact ⟨by simp [HasZero],by simp [total]⟩
  have hp : 0 < ((allBelow (max L 0)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,hv⟩)
  obtain ⟨B,hB,hstep⟩ := step (m:=fun x => ((allBelow x).card:ℝ)*Real.exp (-s*x))
    (L:=max L 0) (mul_pos hp (Real.exp_pos _)) hD.le hC
  refine ⟨B,(le_max_left _ _).trans hB,?_⟩
  rw [← add_assoc B M,show -s * (B + M + (N:ℝ)) = -s*B + -s*(M+(N:ℝ)) by ring,
    Real.exp_add,he] at hstep
  have hcnt : ((allBelow (B+M+N)).card:ℝ) < 4 * ((allBelow B).card:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos (-s*B)).le
    linarith only [hstep]
  apply lt_of_mul_lt_mul_left _ hn0.le
  calc
    _ ≤ ((allBelow (B+M+N)).card:ℝ) := by exact_mod_cast copies (B+M) N
    _ < 4 * ((allBelow B).card:ℝ) := hcnt
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnd.le (Nat.cast_nonneg _)

theorem scarce (M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ B : ℝ, ((neutralBelow (B+M)).card : ℝ) < d * ((allBelow B).card : ℝ) := by
  obtain ⟨B,_,hB⟩ := scarce_above M 0 hd
  exact ⟨B,hB⟩

#print axioms copies
#print axioms discounted
#print axioms scarce_above
#print axioms scarce
end ADM.Slice.Tidal.Fock.Thermal
