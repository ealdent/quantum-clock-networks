import SplitFlatEnergyWick
import SplitCap

/-! # A factorial vacuum bound for all real metric and momentum labels -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem cuts_length {ι : Type} (l : List ι) : (cuts l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cuts, List.length_cons, List.length_map, ih]

private theorem slot_bound {ι : Type} (l : List ι) (f : ι → List ι → ℂ) (B : ℝ)
    (h : ∀ g r, (g,r) ∈ cuts l → ‖f g r‖ ≤ B) :
    ‖slots l f‖ ≤ (l.length:ℝ) * B := by
  rw [slots_index]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun i _ => h _ _ ((cuts l).get_mem i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, cuts_length, nsmul_eq_mul]

theorem fock_covariance_bound (a b : Addr n Slot) :
    ‖(Fock n).C a b‖ ≤ count n / 2 := by
  have hc : 0 ≤ count n / 2 := half_pos (count_pos n) |>.le
  have hr : ((Wave.Cube.frame (n+1)).t : ℂ)^2 = ((count n / 2 : ℝ) : ℂ) := by
    change (Wave.Cube.siteScale (n+1) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
  rw [Fock, W.system, Wave.Frame.family_C]
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,j,_|_⟩ <;>
    by_cases e : x = y ∧ i = j <;>
    simp [Grid.C, e, hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (count_pos n), hc]

/-- At most k! complete matchings contribute, with a covariance of norm
at most M/2 for each matched pair. -/
theorem word_gram_bound (l m : List (Addr n Slot)) :
    ‖Grid.gram ((Fock n).W l 1) ((Fock n).W m 1)‖ ≤
      (l.length.factorial : ℝ) * (count n / 2)^l.length := by
  have hc := count_pos n
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons b m =>
      rw [word_gram_degree _ _ (by simp), norm_zero]
      positivity
  | cons a l ih =>
    by_cases he : (a::l).length = m.length
    · rw [word_gram_step]
      calc
        _ ≤ (m.length : ℝ) * (count n / 2 *
            ((l.length.factorial : ℝ) * (count n / 2)^l.length)) := by
          apply slot_bound
          intro b r _
          rw [norm_mul]
          exact mul_le_mul (fock_covariance_bound a b) (ih r) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [← he, List.length_cons, Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring
    rw [word_gram_degree _ _ he, norm_zero]
    positivity

theorem word_norm_sq (l : List (Addr n Slot)) :
    ‖Finite.embed ((Fock n).W l 1)‖^2 ≤
      (l.length.factorial : ℝ) * (count n / 2)^l.length := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Finite.realizes.inner]
  exact (Complex.re_le_norm _).trans (word_gram_bound l l)

theorem word_norm (l : List (Addr n Slot)) :
    ‖Finite.embed ((Fock n).W l 1)‖ ≤
      Real.sqrt (l.length.factorial : ℝ) * Real.sqrt (count n)^l.length := by
  have hc := count_pos n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (l.length.factorial : ℝ)),
    ← pow_mul, mul_comm l.length 2, pow_mul, Real.sq_sqrt hc.le]
  exact (word_norm_sq l).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (half_le_self hc.le) _) (by positivity))

#print axioms fock_covariance_bound
#print axioms word_gram_bound
#print axioms word_norm_sq
#print axioms word_norm

end ADM.Split.FlatPair
