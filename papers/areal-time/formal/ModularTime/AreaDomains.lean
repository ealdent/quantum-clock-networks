import ModularTime.AreaGeometry
import ModularTime.GowBudget

/-! A summability criterion for equality versus disjointness of weighted
domains. It compares data at one slice, or histories after pulling both
references back to one slice by a symplectic transfer. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

namespace Cov
variable {A B V : Cov}

/-- Lorentzian Gram determinant identity for three real symmetric 2 by 2 forms. -/
theorem gram (A B V : Cov) :
    let a := A.form B
    let b := A.form V
    let c := B.form V
    let M := A.P*(B.Q*V.R-B.R*V.Q)-A.Q*(B.P*V.R-B.R*V.P)+A.R*(B.P*V.Q-B.Q*V.P)
    (a^2-4*A.det*B.det)*(b^2-4*A.det*V.det) -
      (a*b-2*A.det*c)^2 = 4*A.det*M^2 := by
  dsimp only [det,form]
  ring

theorem angular (ha : A.ground) (hb : B.ground) (hv : V.phys) :
    (2*(B.loss V-A.loss B-A.loss V)-A.loss B * A.loss V)^2 ≤
      (A.loss B * (A.loss B + 4))*(A.loss V*(A.loss V+4)) := by
  have h := gram A B V
  dsimp only at h
  rw [ha.2,hb.2] at h
  have ha2 : 0 ≤ (A.form B)^2-4 := by
    have he := nonneg ha hb.phys
    unfold loss at he
    nlinarith
  unfold loss
  linarith only [h,mul_nonneg ha2 (sub_nonneg.mpr hv.2),
    sq_nonneg (A.P*(B.Q*V.R-B.R*V.Q)-A.Q*(B.P*V.R-B.R*V.P)+A.R*(B.P*V.Q-B.Q*V.P))]

abbrev Family := ℕ → Cov

def domain (p : ℝ) (A V : Family) := budget p (fun i => (A i).loss (V i))

section Families
variable {U W Y : Family} {p : ℝ}

theorem domain.transfer (hu : ∀ i, (U i).ground) (hw : ∀ i, (W i).ground)
    (hy : ∀ i, (Y i).phys) (small : ∀ᶠ i in atTop, (U i).loss (W i) ≤ 1)
    (d : domain p U W) (e : domain p W Y) : domain p U Y := by
  unfold domain budget at *
  apply Summable.of_norm_bounded_eventually_nat ((e.mul_left 4).add (d.mul_left 2))
  filter_upwards [small] with i hi
  have h0 := (rpow_pos_of_pos (tick_pos i) (-p)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (nonneg (hu i) (hy i)))]
  exact (mul_le_mul_of_nonneg_left (Cov.transfer (hu i) (hw i) (hy i) hi) h0).trans_eq (by ring)

theorem domain.only_if (hu : ∀ i, (U i).ground) (hw : ∀ i, (W i).ground)
    (hy : ∀ i, (Y i).phys) (small : ∀ᶠ i in atTop, (U i).loss (W i) ≤ 1)
    (a : domain p U Y) (b : domain p W Y) : domain p U W := by
  unfold domain budget at *
  apply Summable.of_norm_bounded_eventually_nat ((a.add b).mul_left 3)
  filter_upwards [small] with i hi
  have h0 := (rpow_pos_of_pos (tick_pos i) (-p)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (nonneg (hu i) (hw i).phys))]
  have hp := price_nonneg (hu i) (hw i)
  have he := price_eq (hu i) (hw i)
  have hv := lower (hu i) (hw i) (hy i)
  have h1 : (U i).price (W i) ≤ 1 := by nlinarith
  have h2 : (U i).loss (W i) ≤ 3*((U i).loss (Y i)+(W i).loss (Y i)) := by
    nlinarith only [h1,hp,he,hv]
  exact (mul_le_mul_of_nonneg_left h2 h0).trans_eq (by ring)

theorem domains (hu : ∀ i, (U i).ground) (hw : ∀ i, (W i).ground)
    (hy : ∀ i, (Y i).phys) (small : ∀ᶠ i in atTop, (U i).loss (W i) ≤ 1) :
    (domain p U W → (domain p U Y ↔ domain p W Y)) ∧
    (¬domain p U W → ¬(domain p U Y ∧ domain p W Y)) := by
  have eq : (fun i => (W i).loss (U i)) = (fun i => (U i).loss (W i)) :=
    funext (fun i => by unfold loss; rw [symm])
  constructor
  · intro d
    refine ⟨domain.transfer hw hu hy ?_ ?_,domain.transfer hu hw hy small d⟩
    · filter_upwards [small] with i hi
      exact (congrFun eq i).le.trans hi
    · unfold domain; rw [eq]; exact d
  · exact fun h a => h (domain.only_if hu hw hy small a.1 a.2)

end Families
end Cov

/-- The exact exponent boundary of a nonnegative sequence with a nonzero
leading term. -/
theorem budget.leading {f : ℕ → ℝ} {C p : ℝ} {d : ℕ}
    (hd : 0 < d) (hc : 0 < C) (hf : ∀ i, 0 ≤ f i)
    (hl : Tendsto (fun i => f i/(tick i)^d) atTop (𝓝 C)) :
    budget p f ↔ p+1 < d := by
  constructor
  · intro h
    by_contra! hn
    have hg : ((d-1:ℕ) : ℝ) ≤ p := by rw [Nat.cast_sub hd, Nat.cast_one]; linarith
    have hs := (budget.nat (a:=d-1)).mp (h.lower hg)
    have he : Summable (fun i => (C/2)*tick i) := by
      refine Summable.of_norm_bounded_eventually_nat hs ?_
      filter_upwards [hl.eventually (lt_mem_nhds (show C/2<C by linarith))] with i hi
      have ht := tick_pos i
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_right hi.le ht.le).trans_eq ?_
      conv_lhs => rw [show d = d-1+1 by omega,pow_succ]
      field_simp
    have hp : 0 < C/2 := by positivity
    exact no_tick ((he.mul_left (C/2)⁻¹).congr (fun i => by field_simp))
  · intro hp
    have h : budget p (fun i => (tick i)^d) :=
      budget.power (a:=d) (C:=1) hp (fun i => by rw [one_mul,abs_of_pos (pow_pos (tick_pos i) d)])
    unfold budget at h ⊢
    apply Summable.of_norm_bounded_eventually_nat (h.mul_left (C+1))
    filter_upwards [hl.eventually (gt_mem_nhds (show C<C+1 by linarith))] with i hi
    have ht := tick_pos i
    have h0 := (rpow_pos_of_pos ht (-p)).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (hf i)),mul_left_comm (C+1)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos ht d)).mp hi.le) h0

end ModularTime.Gowdy
