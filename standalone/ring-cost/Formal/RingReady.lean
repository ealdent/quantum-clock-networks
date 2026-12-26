import Formal.RingTrace

/-!
Pass from complete unnormalized splits to normalized trials. We discard
only outcomes with zero operator on the entire original input. In
particular a dark outcome on the encoded family can still be live.
-/
noncomputable section
namespace RingTrace
open RingObservation RingAffine RingGram RingPlay RingKraus RingCosine
open RingProduct RingForest RingFourier MeasureTheory

variable {I E K J : Type} [Fintype I] [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [Fintype K] [Nonempty K]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K} {a : E}

def keep (N : I → States E K) := Finset.univ.filter (fun i => 0 < charge (N i))

variable {N : I → States E K} {x : I → ℝ}

omit [DecidableEq E] [Nonempty E] in
theorem live_sum {A : Type} [AddCommMonoid A] (ok : ∀ i, Positive (N i)) (f : I → A)
    (zero : ∀ i, charge (N i) = 0 → f i = 0) : (∑ i : ↥(keep N), f i.val) = ∑ i, f i := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_filter_of_ne fun i _ h =>
    (nonneg (ok i)).lt_of_ne fun d => h (zero i d.symm)

omit [Nonempty E] in
theorem Ready.split (ok : Positive M) (same : ∀ i, Change a M (N i))
    (sum : ∑ i, N i a = M a) (each : ∀ i, Ready e R (N i) (x i)) :
    Ready e R M (∑ i, x i) := by
  have ps (i : I) := (each i).ok
  have eq := mass_sum same sum
  refine ⟨ok,?_,?_⟩
  · intro dead
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => nonneg (ps i))).mp (eq.trans dead)
    exact Finset.sum_eq_zero fun i hi => (each i).zero (z i hi)
  · intro live
    have q (i : ↥(keep N)) : 0 < charge (N i.val) := (Finset.mem_filter.mp i.property).2
    let D (i : ↥(keep N)) := Classical.choice ((each i.val).plan (q i))
    let p (i : ↥(keep N)) := charge (N i.val) / charge M
    have mass : ∑ i, p i = 1 := by
      unfold p
      rw [← Finset.sum_div,live_sum ps (fun i => charge (N i)) (fun _ d => d),eq,div_self live.ne']
    refine ⟨graft D (p := p) (fun i => (div_pos (q i) live).le) mass (block ok) ⟨a,?_⟩ ?_ ?_⟩
    · intro i j ne
      simp only [normal,same i.val j ne]
    · intro j
      have d := live_sum ps (fun i => charge (N i) • normal (N i) j)
        (fun _ h => by simp only [h,zero_smul])
      rw [state_sum ok ps same sum] at d
      calc
        _ = (charge M)⁻¹ • ∑ i : ↥(keep N), charge (N i.val) • normal (N i.val) j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [smul_smul,p,div_eq_inv_mul]
        _ = _ := by rw [d,inv_smul_smul₀ live.ne']
    · calc
        _ = ∑ i : ↥(keep N), x i.val / charge M := by
          apply Finset.sum_congr rfl
          intro i _
          have nz := (q i).ne'
          unfold p
          field_simp
        _ = _ := by rw [← Finset.sum_div,live_sum ps x (fun i => (each i).zero)]

def rescale (v : Rows E K) : Rows E K := fun i k =>
  ↑(Real.sqrt (tr (rank v i))⁻¹) * v i k

def factor (v : Rows E K) := ∏ i, Real.sqrt (tr (rank v i))⁻¹

omit [Fintype E] [DecidableEq E] [Nonempty E] [Nonempty K] in
theorem unit_rank (v : Rows E K) : normal (rank v) = rank (rescale v) := by
  funext i
  exact norm_pure _ (inv_nonneg.mpr (trace_nonneg (pure_pos v i))) _

omit [Nonempty E] [Nonempty K] in
theorem normalize (v : Rows E K) (live : 0 < charge (rank v)) :
    charge (rank v) * (factor v)^2 = base E K := by
  have d : (∏ i, tr (rank v i)) * (factor v)^2 = 1 := by
    unfold factor
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    have pos := live_trace (pure_pos v) live i
    rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ pos.ne']
  rw [charge,mul_assoc,d,mul_one]

omit [DecidableEq E] [Nonempty E] [Nonempty K] in
theorem unit_signal (e : Basis E J K) (v : Rows E K) (s : Finset E) :
    signal e (rescale v) s = (↑(factor v) : ℂ) * signal e v s := by
  simp only [signal,reduceBra,rescale,Finset.prod_mul_distrib,factor,Complex.ofReal_prod,
    ← Finset.mul_sum]
  ring

omit [Nonempty E] in
theorem payoff (e : Basis E J K) (R : RingHaar.Ring E) (v : Rows E K) (U : Report E)
    (live : 0 < charge (rank v)) :
    physical R (signal e v) U 1 / charge (rank v) =
    physical R (signal e (rescale v)) U (base E K) := by
  have scale (z : E → Circle) : wave R (signal e (rescale v)) z =
      (↑(factor v) : ℂ) * wave R (signal e v) z := by
    simp only [wave,unit_signal,mul_assoc,Finset.mul_sum]
  have step (j : E) (z : E → Circle) :
      ‖wave R (signal e (rescale v)) z‖^2 * cosine R (U.value j) j z =
        (factor v)^2 * (‖wave R (signal e v) z‖^2 * cosine R (U.value j) j z) := by
    rw [scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
  simp only [physical,step,integral_const_mul,← Finset.mul_sum,RingScore.scale,mul_one]
  have h := (base_ok E K).1.ne'
  rw [div_eq_iff live.ne',mul_comm _ (charge _),← mul_div_assoc,← mul_assoc,normalize v live]
  rw [mul_comm _ (base E K),mul_div_mul_left _ _ h]

omit [DecidableEq E] [Nonempty E] in
theorem dead_signal (e : Basis E J K) (v : Rows E K) (dead : charge (rank v) = 0) :
    signal e v = 0 := by
  obtain ⟨i,hi,z⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp dead).resolve_left (base_ok E K).1.ne')
  have d := trace_null (pure_pos v i) z
  have f (k : K) : v i k = 0 := by
    have diag := pure_diag (v i) k
    change ((rank v i) k k).re = _ at diag
    rw [d] at diag
    simpa using diag.symm
  funext s
  rw [signal,reduceBra,Finset.sum_eq_zero,mul_zero,Pi.zero_apply]
  intro j _
  exact Finset.prod_eq_zero hi (f _)

theorem Ready.leaf (e : Basis E J K) (R : RingHaar.Ring E) (v : Rows E K) (U : Report E) :
    Ready e R (rank v) (physical R (signal e v) U 1) := by
  refine ⟨pure_pos _,?_,?_⟩
  · intro dead
    simp [dead_signal e v dead,physical,wave]
  · intro live
    have ok := block (pure_pos v)
    rw [unit_rank] at ok
    rw [unit_rank v,payoff e R v U live]
    exact ⟨single _ _ _ _ ok⟩

end RingTrace
