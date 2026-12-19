import Formal.RingRun

/-!
At a fixed acting station, the pair consisting of its effect and the
whole vector of continuation scores is closed under addition and
nonnegative rescaling. Neither scores alone nor effects alone suffice.
-/
noncomputable section
namespace RingScale
open RingRun RingAffine RingObservation RingGram RingForest RingHaar
open RingFourier RingProduct RingTrace RingCosine MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {E K J : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [Fintype K] [Nonempty K] {e : Basis E J K} {R : RingHaar.Ring E}
    {x y : E → ℝ} {M : States E K}

def times (a : E) (r : ℝ) (M : States E K) := Function.update M a (r • M a)
def changeRow (a : E) (r : ℝ) (v : Rows E K) :=
  Function.update v a (fun k => (↑(Real.sqrt r) : ℂ) * v a k)

omit [Fintype E] [Nonempty E] [Fintype K] [Nonempty K] in
theorem row_times (a : E) {r : ℝ} (hr : 0 ≤ r) (v : Rows E K) :
    rank (changeRow a r v) = times a r (rank v) := by
  funext j
  by_cases d : j = a
  · subst j
    simp only [rank,changeRow,times,Function.update_self,RingKraus.norm_pure r hr]
  · simp [rank,changeRow,times,d]

omit [Nonempty E] [Fintype K] [Nonempty K] in
theorem signal_times (e : Basis E J K) (a : E) (r : ℝ) (v : Rows E K) (s : Finset E) :
    signal e (changeRow a r v) s = (↑(Real.sqrt r) : ℂ) * signal e v s := by
  have d (f : J) : (∏ i, changeRow a r v i (e (s,f) i)) =
      (↑(Real.sqrt r) : ℂ) * ∏ i, v i (e (s,f) i) := by
    have eq : (∏ i ∈ Finset.univ.erase a, changeRow a r v i (e (s,f) i)) =
        ∏ i ∈ Finset.univ.erase a, v i (e (s,f) i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [changeRow,(Finset.mem_erase.mp hi).1]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),eq,
      ← Finset.mul_prod_erase Finset.univ (fun i => v i (e (s,f) i)) (Finset.mem_univ a)]
    simp [changeRow,mul_assoc]
  simp only [signal,reduceBra,d,← Finset.mul_sum]
  ring

omit [Nonempty E] [Fintype K] [Nonempty K] in
theorem score_times (e : Basis E J K) (R : RingHaar.Ring E) (a : E) {r : ℝ}
    (hr : 0 ≤ r) (v : Rows E K) (U : Report E) :
    contribution R (signal e (changeRow a r v)) U = r • contribution R (signal e v) U := by
  have d (z : E → Circle) : wave R (signal e (changeRow a r v)) z =
      (↑(Real.sqrt r) : ℂ) * wave R (signal e v) z := by
    simp only [wave,signal_times,mul_assoc,Finset.mul_sum]
  funext j
  have f (z : E → Circle) :
      ‖wave R (signal e (changeRow a r v)) z‖^2 * cosine R (U.value j) j z =
        r * (‖wave R (signal e v) z‖^2 * cosine R (U.value j) j z) := by
    rw [d,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr,mul_assoc]
  simp only [contribution,Pi.smul_apply,smul_eq_mul,f,integral_const_mul,mul_div_assoc]

omit [Fintype E] [Nonempty E] [Nonempty K] in
theorem updated (h : Positive M) (a : E) {P : Mat K} (hp : P.PosSemidef) :
    Positive (Function.update M a P) := by
  intro j
  by_cases d : j = a
  · subst j; simpa
  · rw [Function.update_of_ne d]
    exact h j

omit [Nonempty E] [Nonempty K] in
theorem scale (a : E) {r : ℝ} (hr : 0 ≤ r) (h : Run e R M x) :
    Run e R (times a r M) (r • x) := by
  induction h with
  | row v U =>
    rw [← row_times a hr,← score_times e R a hr]
    exact Run.row _ _
  | @split I _ b P N y ok same total _ ih =>
    rw [Finset.smul_sum]
    apply Run.split (a := b) (N := fun i => times a r (N i))
      (updated ok a ((ok a).smul hr)) _ _ ih
    · intro i j d
      by_cases q : j = a
      · subst j
        simp only [times,Function.update_self,same i a d]
      · simp only [times,Function.update_of_ne q,same i j d]
    · by_cases q : b = a
      · subst b; simp only [times,Function.update_self,← Finset.smul_sum,total]
      · simp only [times,Function.update_of_ne q,total]

omit [Nonempty E] [Nonempty K] in
theorem zero (a : E) (ok : Positive M) :
    Run e R (Function.update M a 0) 0 := by
  let N : Empty → States E K := Empty.elim
  let y : Empty → E → ℝ := Empty.elim
  have d := Run.split (e := e) (R := R) (a := a) (N := N) (x := y)
    (updated ok a Matrix.PosSemidef.zero) (fun i => i.elim) (by simp) (fun i => i.elim)
  simpa using d

theorem add (a : E) (ok : Positive M) {P Q : Mat K}
    (h : Run e R (Function.update M a P) x) (k : Run e R (Function.update M a Q) y) :
    Run e R (Function.update M a (P + Q)) (x + y) := by
  have u : P.PosSemidef := by simpa using h.ready.ok a
  have v : Q.PosSemidef := by simpa using k.ready.ok a
  let N : Fin 2 → States E K := ![Function.update M a P,Function.update M a Q]
  let f : Fin 2 → E → ℝ := ![x,y]
  have terms (i : Fin 2) : Run e R (N i) (f i) := by fin_cases i; exact h; exact k
  have same (i : Fin 2) : Change a (Function.update M a (P + Q)) (N i) := by
    intro j ne
    fin_cases i <;> simp [N,ne]
  have d := Run.split (updated ok a (u.add v)) same (by simp [N,Fin.sum_univ_two]) terms
  simpa [f,Fin.sum_univ_two] using d

end RingScale
