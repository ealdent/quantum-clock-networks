import AlgebraicWeakMoving

/-! # No normalized vectors survive varying weakly symmetric cutoffs

The right-hand side is evaluated using the cutoff inner product itself.
There is no fixed limiting space, embedding or limiting right-hand pairing.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

def pullback {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j : Wave →ₗ[ℂ] E) : Form (starRingEnd ℂ) :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun p q => ⟪j p,j q⟫_ℂ)
    (fun _ _ _ => by simp only [map_add,inner_add_left])
    (fun _ _ _ => by simp only [map_smul,inner_smul_left,smul_eq_mul])
    (fun _ _ _ => by simp only [map_add,inner_add_right])
    (fun _ _ _ => by simp only [map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply])

theorem pullback_diag {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j : Wave →ₗ[ℂ] E) (p : Wave) : pullback j p p = (‖j p‖ : ℂ)^2 :=
  inner_self_eq_norm_sq_to_K _

/-- Finite tests for a chosen wave. The same tests and constant work
across every cutoff space, first-image family and linear pullback. -/
theorem normalized_obstruction (p : Wave) :
    ∃ (s : Finset Test) (ε : ℝ), 0 < ε ∧
      ∀ {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
        (j : Wave →ₗ[ℂ] E) (B : R → Wave → E), ‖j p‖ = 1 →
        ∃ t ∈ s, ε ≤ ‖cross B t.N t.M t.p t.p -
          Complex.I * ⟪j t.p,j (S t.N t.M t.p)⟫_ℂ‖ := by
  obtain ⟨s,ε,hε,h⟩ := uniform_obstruction (starRingEnd ℂ) p p
  refine ⟨s,ε,hε,?_⟩
  intro E _ _ j B hj
  have hp : pullback j p p = 1 := by rw [pullback_diag,hj,Complex.ofReal_one,one_pow]
  obtain ⟨t,ht,he⟩ := h (pullback j) (fun t => cross B t.N t.M t.p t.p) (ne_of_eq_of_ne hp one_ne_zero)
  rw [hp,norm_one,mul_one,Test.error,cross_re,abs_zero,add_zero] at he
  exact ⟨t,ht,he⟩

variable {ι : Type*} {l : Filter ι}
  {K : ι → Type*} [∀ a, SeminormedAddCommGroup (K a)] [∀ a, InnerProductSpace ℂ (K a)]
  (j : ∀ a, Wave →ₗ[ℂ] K a)

/-- Strong collapse of every individual test vector in the moving spaces. -/
theorem collapse (C : ι → R → R → Wave → ℂ)
    (hs : ∀ N M, Forward N → Forward M → ∀ p, Tendsto (fun i => (C i N M p).re) l (𝓝 0))
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun i => C i N M p - Complex.I * ⟪j i p,j i (S N M p)⟫_ℂ) l (𝓝 0))
    (p : Wave) : Tendsto (fun i => ‖j i p‖) l (𝓝 0) := by
  have e := moving_weak (fun i => pullback (j i)) C hs hc p p
  simp only [pullback_diag] at e
  simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using e.norm.sqrt

theorem form_collapse (B : ∀ a, R → Wave → K a)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => cross (B a) N M p p -
        Complex.I * ⟪j a p,j a (S N M p)⟫_ℂ) l (𝓝 0))
    (p : Wave) : Tendsto (fun a => ‖j a p‖) l (𝓝 0) := by
  refine collapse j (fun a N M q => cross (B a) N M q q) ?_ hc p
  intro N M _ _ q
  simp only [cross_re]
  exact tendsto_const_nhds

theorem symmetric_collapse (A : ∀ a, R → K a → K a)
    (hs : ∀ a N M, Forward N → Forward M → ∀ p,
      ⟪j a p,A a N (A a M (j a p))⟫_ℂ = ⟪A a N (j a p),A a M (j a p)⟫_ℂ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => ⟪j a p,A a N (A a M (j a p)) - A a M (A a N (j a p))⟫_ℂ -
        Complex.I * ⟪j a p,j a (S N M p)⟫_ℂ) l (𝓝 0))
    (p : Wave) : Tendsto (fun a => ‖j a p‖) l (𝓝 0) := by
  refine form_collapse j (fun a N q => A a N (j a q)) ?_ p
  intro N M hn hm q
  simpa only [inner_sub_right,fun a => hs a N M hn hm q,fun a => hs a M N hm hn q,
    cross] using hc N M hn hm q

#print axioms normalized_obstruction
#print axioms collapse
#print axioms form_collapse
#print axioms symmetric_collapse
end ADM.Quantum.Algebraic.Weak
