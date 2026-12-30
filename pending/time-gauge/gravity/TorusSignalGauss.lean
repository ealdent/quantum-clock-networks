import TorusSignalMoments

/-! # Exact Gaussian moments of two complex coordinates -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open Bargmann (mono)
namespace Gaussian

/-- Algebraic linearity for expanding finite sums of integrable polynomials.
    The value of an extension outside the integrable subspace is never used. -/
private theorem extend_integral :
    ∃ A : (Labels → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f (law AllMode) →
      A f = ∫ z, f z ∂law AllMode := by
  let S : Submodule ℂ (Labels → ℂ) :=
    { carrier := {f | Integrable f (law AllMode)}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun {f g} (hf : Integrable f _) (hg : Integrable g _) => hf.add hg
      smul_mem' := fun c f (hf : Integrable f _) => hf.smul c }
  let I : S →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ z, f.val z ∂law AllMode
      map_add' := fun f g => integral_add (f.property : Integrable f.val (law AllMode))
        (g.property : Integrable g.val (law AllMode))
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨A,hA⟩ := I.exists_extend
  exact ⟨A,fun f hf => DFunLike.congr_fun hA (⟨f,hf⟩ : S)⟩

def avg : (Labels → ℂ) →ₗ[ℂ] ℂ := Classical.choose extend_integral

theorem avg_eq {f : Labels → ℂ} (hf : Integrable f (law AllMode)) :
    avg f = ∫ z, f z ∂law AllMode := Classical.choose_spec extend_integral f hf

theorem avg_real {f : Labels → ℝ} (hf : Integrable f (law AllMode)) :
    avg (fun z => (f z : ℂ)) = Complex.ofReal (∫ z, f z ∂law AllMode) := by
  exact (avg_eq (f:=fun z => (f z : ℂ)) hf.ofReal).trans integral_complex_ofReal

private theorem mono_int (μ ν : Multiset AllMode) :
    Integrable (fun z => mono μ z * conj (mono ν z)) (law AllMode) := by
  have a (k : Multiset AllMode) : Integrable (fun z => ‖mono k z‖) (law AllMode) := by
    have hc := (coeff_mem k).integrable (by norm_num)
    have hp : 0 < factorials k := Finset.prod_pos fun _ _ => by positivity
    have eq : (fun z : Labels => ‖mono k z‖) =
        (fun z : Labels => ‖conj (coeff k z)‖ * Real.sqrt (factorials k)) := by
      funext z
      rw [Complex.norm_conj,coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hp),div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
    rw [eq]
    exact hc.norm.mul_const _
  have m (k : Multiset AllMode) : Measurable (mono k) := by
    induction k using Multiset.induction_on with
    | empty => simp only [show mono (0 : Multiset AllMode) = fun _ => 1 from funext Bargmann.mono_zero]
               exact measurable_const
    | cons i σ ih =>
      rw [show mono (i ::ₘ σ) = fun z => z i * mono σ z from funext (Bargmann.mono_cons i σ)]
      exact (measurable_pi_apply i).mul ih
  refine (a (μ+ν)).mono' (((m μ).mul (continuous_star.measurable.comp (m ν))).aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [mono,Multiset.map_add,Multiset.prod_add,norm_mul,Complex.norm_conj,le_refl]

theorem mono_rule (μ ν : Multiset AllMode) :
    avg (fun z => mono μ z * conj (mono ν z)) =
      if μ = ν then (factorials μ : ℂ) else 0 := by
  rw [avg_eq (mono_int μ ν)]
  have he := matrix_one μ ν
  have hp (k : Multiset AllMode) : 0 < factorials k :=
    Finset.prod_pos fun _ _ => by positivity
  simp only [matrix,Complex.ofReal_one,mul_one,coeff,map_div₀,Complex.conj_ofReal,
    div_mul_div_comm,integral_div] at he
  rw [div_eq_iff (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (hp μ)).ne')
    (by exact_mod_cast (Real.sqrt_pos.mpr (hp ν)).ne'))] at he
  rw [he]
  split
  · rename_i e
    subst ν
    rw [one_mul,← Complex.ofReal_mul,Real.mul_self_sqrt (hp μ).le]
  rw [zero_mul]

private def powers (i j : AllMode) (r s : ℕ) :=
  Multiset.replicate r i + Multiset.replicate s j

private theorem fac_rep (i : AllMode) (r : ℕ) :
    factorials (Multiset.replicate r i) = (r.factorial : ℝ) := by
  cases r with
  | zero => simp [factorials]
  | succ n =>
    have he : (Multiset.replicate (n+1) i).toFinset = {i} := by
      ext k
      simp only [Multiset.mem_toFinset,Multiset.mem_replicate,Finset.mem_singleton,
        ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and]
    rw [factorials,he,Finset.prod_singleton,Multiset.count_replicate_self]

/-- The two independent complex Gaussian coordinates, with no restrictions on other slots. -/
def mon (i j : AllMode) (p q r s : ℕ) (z : Labels) :=
  z i^p * z j^q * conj (z i)^r * conj (z j)^s

def val (p q r s : ℕ) : ℂ :=
  if p = r ∧ q = s then (p.factorial:ℂ) * (q.factorial:ℂ) else 0

theorem mon_rule {i j : AllMode} (hij : i ≠ j) (p q r s : ℕ) :
    avg (mon i j p q r s) = val p q r s := by
  have hdis : Disjoint (Multiset.replicate p i).toFinset (Multiset.replicate q j).toFinset := by
    simp only [Finset.disjoint_left,Multiset.mem_toFinset,Multiset.mem_replicate]
    rintro k ⟨_,rfl⟩ ⟨_,h⟩
    exact hij h
  have he : powers i j p q = powers i j r s ↔ p=r ∧ q=s := by
    refine ⟨fun a => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
    have hi := congrArg (Multiset.count i) a
    have hj := congrArg (Multiset.count j) a
    simp [powers,Multiset.count_replicate,hij,Ne.symm hij] at hi hj
    exact ⟨hi,hj⟩
  have e : mon i j p q r s = fun z => mono (powers i j p q) z * conj (mono (powers i j r s) z) := by
    funext z
    simp only [mon,powers,mono,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,
      Multiset.prod_replicate,map_mul,map_pow,mul_assoc]
  rw [e,mono_rule,val]
  simp only [he]
  rw [powers,factorials_add hdis,fac_rep,fac_rep,Complex.ofReal_mul]
  simp

#print axioms mon_rule
end Gaussian
end ADM.Quantum.AntiWick.Infinite.Signal
