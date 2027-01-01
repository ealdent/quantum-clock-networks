import TorusOsgoodMixed

/-! # First derivative control of a scaled anti-Wick commutator

Only the excited Hermite rows survive the cancellation of the raw products.
One occupied mode per such row suffices for the weighted estimate. -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct

open MeasureTheory
open scoped InnerProductSpace
open AntiWick (Fock)
open AntiWick.Infinite (analyze law diagonal diagonal_integrable)

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
  {F G : Symbol2 κ} {W V : κ → ℝ} {C : Probe κ} {h : ℝ}

private theorem weighted_pair {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (h : 1 ≤ w * v)
    (a b : ℝ) : b * a + a * b ≤ w * a^2 + v * b^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [sq_nonneg (w * a^2 - v * b^2),
    mul_le_mul_of_nonneg_right h (sq_nonneg (a * b))]

private theorem occupied (hW : ∀ i, 0 ≤ W i) (hV : ∀ i, 0 ≤ V i)
    (hWV : ∀ i, 1 ≤ W i * V i) (r : Row κ) (hr : r.1 ≠ 0) (a b : ℝ) :
    b * a + a * b ≤ ∑ i, (r.1.count i : ℝ) * (W i * a^2 + V i * b^2) := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hr
  have hn (j) : 0 ≤ W j * a^2 + V j * b^2 :=
    add_nonneg (mul_nonneg (hW j) (sq_nonneg _)) (mul_nonneg (hV j) (sq_nonneg _))
  have hcount : 1 ≤ (r.1.count i : ℝ) := by
    exact_mod_cast Multiset.one_le_count_iff_mem.mpr hi
  refine (weighted_pair (hW i) (hV i) (hWV i) a b).trans ?_
  exact (le_mul_of_one_le_left (hn i) hcount).trans
    (Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg (r.1.count j)) (hn j))
      (Finset.mem_univ i))

/-- Subtract the ground sector before antisymmetrizing the products. -/
private theorem excited_sum (F G : Symbol2 κ) (x : Fock κ) :
    HasSum (fun r : Row κ => if r.1 = 0 then 0 else overlap F G x x r)
      (⟪x,rawProduct F G x⟫_ℂ - ⟪x,(F.op * G.op) x⟫_ℂ) := by
  rw [rawProduct_form]
  refine ((gauss_sum (F.env.mult x) (G.env.mult x)).sub (ground_pair F G x x)).congr_fun
    fun r => ?_
  by_cases hr : r.1 = 0 <;> simp [hr, overlap, Envelope.level]

private def energy (F G : Symbol2 κ) (W V : κ → ℝ) (z : κ → ℂ) : ℝ :=
  ∑ i, (W i * ‖(F.grad i).val z‖^2 + V i * ‖(G.grad i).val z‖^2)

/-- The one-mode gradient identities give the exact weighted row sum. -/
private theorem energy_sum (F G : Symbol2 κ) (W V : κ → ℝ) (x : Fock κ) :
    meanOK x (energy F G W V) ∧
    HasSum (fun r : Row κ => ∑ i, (r.1.count i : ℝ) *
      (W i * ‖F.env.level r x‖^2 + V i * ‖G.env.level r x‖^2))
      (meanSq x (energy F G W V)) := by
  have hi (A : Symbol2 κ) (i : κ) :
      Integrable (fun z => ‖(A.grad i).val z‖^2 * ‖analyze κ x z‖^2) (law κ) :=
    (A.grad i).sq_int x
  have hm (i : κ) (_ : i ∈ Finset.univ) :=
    ((hi F i).const_mul (W i)).add'' ((hi G i).const_mul (V i))
  simp only [meanOK, meanSq, energy, Finset.sum_mul, add_mul, mul_assoc]
  refine ⟨integrable_finset_sum _ hm, ?_⟩
  rw [integral_finset_sum _ hm]
  refine hasSum_sum (s := Finset.univ) ?_
  intro i _
  rw [integral_add ((hi F i).const_mul _) ((hi G i).const_mul _),
    integral_const_mul, integral_const_mul]
  simpa only [countOn, firstCost, Finset.sum_singleton, meanSq, mul_add, mul_left_comm] using
    ((first_sum {i} F x).mul_left (W i)).add ((first_sum {i} G x).mul_left (V i))

/-- The scaled bracket itself is controlled by a pointwise first derivative budget. -/
theorem finite_comm (hh : 0 < h) (hW : ∀ i, 0 ≤ W i) (hV : ∀ i, 0 ≤ V i)
    (hWV : ∀ i, 1 ≤ W i * V i)
    (hc : ∀ z, (∑ i, (W i * ‖(F.grad i).val z‖^2 + V i * ‖(G.grad i).val z‖^2)) ≤ h * C.value z)
    (x : Fock κ) : |expect (bracket h F.op G.op) x| ≤ expect C.op x := by
  obtain ⟨hi, hs⟩ := energy_sum F G W V x
  have he := (excited_sum G F x).sub (excited_sum F G x)
  rw [rawProduct_comm G F, sub_sub_sub_cancel_left] at he
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [bracket, ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, norm_div,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, one_div,
    inv_mul_le_iff₀ hh, ContinuousLinearMap.sub_apply, inner_sub_right]
  refine (he.norm_le_of_bounded hs ?_).trans ?_
  · intro r
    by_cases hr : r.1 = 0
    · simp [hr]
    simp only [hr, if_false, overlap]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans (occupied hW hV hWV r hr _ _))
  · rw [expect, Probe.op, diagonal, Complex.ofReal_re, ← integral_const_mul]
    refine integral_mono hi ((diagonal_integrable C.value C.measurable C.bounded x).const_mul h)
      fun z => ?_
    rw [← mul_assoc h]
    exact mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)

/-- The same bound holds for an arbitrary Fock vector, including entangled spectators. -/
theorem tower_comm (hh : 0 < h) (hW : ∀ i, 0 ≤ W i) (hV : ∀ i, 0 ≤ V i)
    (hWV : ∀ i, 1 ≤ W i * V i)
    (hc : ∀ z, (∑ i, (W i * ‖(F.grad i).val z‖^2 + V i * ‖(G.grad i).val z‖^2)) ≤ h * C.value z)
    (e : κ ↪ ι) (x : Fock ι) :
    |expect (bracket h (F.extend e).op (G.extend e).op) x| ≤ expect (C.extend e).op x := by
  have hb := ((spectator_extend e F.toProbe).bracket (spectator_extend e G.toProbe) h).forms x
  rw [← Real.norm_eq_abs]
  refine hb.norm_le_of_bounded ((spectator_extend e C).forms x) fun a => ?_
  rw [Real.norm_eq_abs]
  exact finite_comm hh hW hV hWV hc (slice a x)

#print axioms finite_comm
#print axioms tower_comm
end ADM.Quantum.Osgood.Fluct
