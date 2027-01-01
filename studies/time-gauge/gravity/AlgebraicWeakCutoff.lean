import AlgebraicWeak

/-! # Symmetric cutoffs on variable cores

There are two versions. The form commutator only requires first images.
Where products exist, symmetry is needed only on the tested vectors and
their first images. No convergence of any one normal is required.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

section Single
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The weak form of a commutator given the first images B N p.
There is no common domain of products in this definition. -/
def cross (B : R → Wave → E) (N M : R) (p q : Wave) : ℂ :=
  ⟪B N p,B M q⟫_ℂ - ⟪B M p,B N q⟫_ℂ

theorem cross_skew (B : R → Wave → E) (N M : R) (p q : Wave) :
    cross B N M p q = -conj (cross B N M q p) := by
  rw [cross,cross,map_sub,inner_conj_symm,inner_conj_symm,neg_sub]

theorem cross_re (B : R → Wave → E) (N M : R) (p : Wave) :
    (cross B N M p p).re = 0 := by
  rw [cross,Complex.sub_re,sub_eq_zero]
  exact inner_re_symm (𝕜 := ℂ) _ _

variable {D : Type*} (e : D → E) (j : Wave → D) (A : R → D → D)

def element (N M : R) (p q : Wave) : ℂ :=
  ⟪e (j p), e (A N (A M (j q))) - e (A M (A N (j q)))⟫_ℂ

/-- Only the real defect from transferring one normal across the pairing. -/
def defect (N M : R) (p : Wave) : ℝ :=
  (⟪e (j p), e (A N (A M (j p)))⟫_ℂ - ⟪e (A N (j p)),e (A M (j p))⟫_ℂ).re

theorem element_re (N M : R) (p : Wave) :
    (element e j A N M p p).re = defect e j A N M p - defect e j A M N p := by
  rw [element,inner_sub_right,defect,defect,Complex.sub_re,Complex.sub_re,Complex.sub_re]
  have h := inner_re_symm (𝕜 := ℂ) (e (A N (j p))) (e (A M (j p)))
  change (⟪e (A N (j p)),e (A M (j p))⟫_ℂ).re = (⟪e (A M (j p)),e (A N (j p))⟫_ℂ).re at h
  linarith only [h]

end Single

variable {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)
  {ι : Type*} {l : Filter ι} [l.NeBot]
  {K : ι → Type*} [∀ a, SeminormedAddCommGroup (K a)] [∀ a, InnerProductSpace ℂ (K a)]

theorem form_zero (B : ∀ a, R → Wave → K a)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => cross (B a) N M p p) l (𝓝 (target F N M p p))) : F = 0 := by
  refine diagonal_zero F (l := l) (fun a N M p => cross (B a) N M p p)
    (fun N M hn hm p => (Complex.continuous_re.tendsto _).comp (hc N M hn hm p)) ?_
  intro N M _ _ p
  simp only [cross_re]
  exact tendsto_const_nhds

variable {D : ι → Type*} (e : ∀ a, D a → K a) (j : ∀ a, Wave → D a)
  (A : ∀ a, R → D a → D a)

/-- Even the two real transfer errors may vary, provided their
difference tends to zero. The cutoff spaces may all be different. -/
theorem approximate_zero
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => (element (e a) (j a) (A a) N M p p).re) l
        (𝓝 (target F N M p p).re))
    (hs : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => defect (e a) (j a) (A a) N M p -
        defect (e a) (j a) (A a) M N p) l (𝓝 0)) : F = 0 := by
  refine diagonal_zero F (l := l) (fun a N M p => element (e a) (j a) (A a) N M p p) hc ?_
  simpa only [element_re] using hs

theorem core_zero
    (hs : ∀ a N M, Forward N → Forward M → ∀ p,
      ⟪e a (j a p), e a (A a N (A a M (j a p)))⟫_ℂ =
        ⟪e a (A a N (j a p)),e a (A a M (j a p))⟫_ℂ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p,
      Tendsto (fun a => element (e a) (j a) (A a) N M p p) l
        (𝓝 (target F N M p p))) : F = 0 := by
  refine approximate_zero F e j A (l := l)
    (fun N M hn hm p => (Complex.continuous_re.tendsto _).comp (hc N M hn hm p)) ?_
  intro N M hn hm p
  simp only [defect,fun a => hs a N M hn hm p,fun a => hs a M N hm hn p,sub_self]
  exact tendsto_const_nhds

/-- Arbitrary ambient representatives of operators on lapse-dependent
domains. Only membership of the products actually tested is used. -/
theorem operator_zero (v : ∀ a, Wave → K a) (B : ∀ a, R → K a → K a)
    (dom : ∀ a, R → Set (K a))
    (hv : ∀ a N, Forward N → ∀ p, v a p ∈ dom a N)
    (hb : ∀ a N M, Forward N → Forward M → ∀ p, B a M (v a p) ∈ dom a N)
    (hs : ∀ a N, Forward N → ∀ x ∈ dom a N, ∀ y ∈ dom a N,
      ⟪x, B a N y⟫_ℂ = ⟪B a N x, y⟫_ℂ)
    (hc : ∀ N M, Forward N → Forward M → ∀ p q,
      Tendsto (fun a => ⟪v a p, B a N (B a M (v a q)) - B a M (B a N (v a q))⟫_ℂ)
        l (𝓝 (Complex.I * F p (S N M q)))) : F = 0 :=
  core_zero F (l := l) (K := K) (D := K) (fun _ => id) v B
    (fun a N M hn hm p => hs a N hn _ (hv a N hn p) _ (hb a N M hn hm p))
    (fun N M hn hm p => hc N M hn hm p p)

#print axioms cross_skew
#print axioms form_zero
#print axioms approximate_zero
#print axioms core_zero
#print axioms operator_zero
end ADM.Quantum.Algebraic.Weak
