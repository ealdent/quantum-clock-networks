import ModularTime.ChainSignal

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

variable {m n k p : ℕ} {f g : ℝ → ℝ}

theorem periodic_zero {x : ℕ → ℝ} (a : Summable x) (h : 0 < n)
    (step : ∀ k : ℕ, p < k → x k=x (k+2*n)) (e : p < k) : x k=0 := by
  have z : ∀ i : ℕ, x (k+i*(2*n)) = x k := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← step (k+i*(2*n)) (by omega),ih]
  have r : StrictMono (fun i : ℕ => k+i*(2*n)) :=
    strictMono_nat_of_lt_succ fun i => by
      change k+i*(2*n) < k+(i+1)*(2*n)
      rw [Nat.add_mul,one_mul]; omega
  have b := a.tendsto_atTop_zero.comp r.tendsto_atTop
  simp only [Function.comp_def,z] at b
  exact tendsto_nhds_unique tendsto_const_nhds b

theorem high_zero {x : ℕ → ℝ} (a : Summable x) (h : 0 < n)
    (low : Low (p+n) (fun t => S n t*series x t)) (e : p < k) : x k=0 := by
  apply periodic_zero a h _ e
  intro j v
  have z := low.zero (j+n) (by omega)
  rw [high_pair (by omega : 0 < j) n a] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))

theorem series_sub {x y : ℕ → ℝ} (a : Summable x) (b : Summable y) (t : ℝ) :
    series (x-y) t = series x t - series y t := by
  simp only [series,Pi.sub_apply,sub_mul]
  exact (uniform a t).tsum_sub (uniform b t)

/-- Input to the inversion after subtracting the identified prefix.
The orientation factor multiplying Q is common to both models. -/
def observed (p n : ℕ) (Q : ℝ → ℝ) (l : ℝ) (x : ℕ → ℝ) (t : ℝ) :=
  S n t*(l^2*C p t+series x t) + 2*l*Q t

theorem high_equal {a b : ℝ} {x y : ℕ → ℝ} (dx : Summable x) (dy : Summable y)
    (q : Signal p n f) (eq : observed p n f a x = observed p n f b y)
    (e : p < k) : x k = y k := by
  obtain ⟨u,v,d,_⟩ := q.properties
  have z : (fun t => S n t*series (x-y) t) =
      fun t => (b^2-a^2)*(S n t*C p t) + (2*b-2*a)*f t := by
    funext t
    have r := congrFun eq t
    unfold observed at r
    rw [series_sub dx dy]
    linarith
  apply sub_eq_zero.mp
  change (x-y) k = 0
  apply high_zero (x := x-y) (dx.sub dy) (show 0 < n by omega) _ e
  rw [z]
  exact (((sc_low _ _).mono (by omega)).mul _).add (d.mul _)

end ModularTime.Harmonics

