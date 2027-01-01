import DiffJetVariation

/-! # Every nonlinear chain-rule correction vanishes to first order -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : E → E} {k m n : ℕ} {x : E}

/-- One vanishing linear coefficient and one linearly vanishing multilinear argument. -/
theorem flat_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : B →L[ℝ] ContinuousMultilinearMap ℝ V E)
    {p : ℝ → B} {q : ℝ → ∀ i, V i}
    (hp : ContDiffAt ℝ ω p 0) (hq : ContDiffAt ℝ ω q 0)
    (hz : p 0 = 0) (i : ι) (w : V i) (he : ∀ t : ℝ, q t i = t • w) :
    HasDerivAt (fun t => A (p t) (q t)) 0 0 := by
  let r := fun t => Function.update (q t) i w
  have hr : ContDiffAt ℝ ω r 0 := by
    apply contDiffAt_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [r,Function.update_self]
      exact contDiffAt_const
    · simp only [r,Function.update_of_ne hj]
      exact contDiffAt_pi.mp hq j
  have ha : ContDiffAt ℝ ω (fun t => A (p t) (r t)) 0 :=
    A.cpolynomialAt_uncurry_of_multilinear.contDiffAt.comp₂ hp hr
  have e : (fun t => A (p t) (q t)) = (fun t => t • A (p t) (r t)) := by
    funext t
    rw [show r t = Function.update (q t) i w from rfl,
      ← ContinuousMultilinearMap.map_update_smul,← he,Function.update_eq_self]
  rw [e]
  simpa only [id_eq,hz,map_zero,ContinuousMultilinearMap.zero_apply,zero_smul,smul_zero,add_zero]
    using (hasDerivAt_id (0:ℝ)).fun_smul (ha.differentiableAt le_top).hasDerivAt

theorem large_block (c : OrderedFinpartition n) (h : c.length < n) :
    ∃ i, 1 < c.partSize i := by
  have e : ∑ j, c.partSize j = n := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  by_contra! hn
  have he : ∑ j, c.partSize j ≤ ∑ _ : Fin c.length, 1 :=
    sum_le_sum (fun i _ => hn i)
  simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  exact h.not_ge he

/-- A summand with at most k blocks has an input of order at least two.
For more than k blocks the two outer derivatives vanish separately. -/
theorem term_initial [CompleteSpace E] (hh : ContDiffAt ℝ n h x) (hk : 1 ≤ k) (hn : k < n)
    (c : OrderedFinpartition n) :
    HasDerivAt (fun t => term x (outer k h x t) (path h t) c - term x id (path h t) c) 0 0 := by
  by_cases hl : c.length ≤ k
  · obtain ⟨i,hi⟩ := large_block c (hl.trans_lt hn)
    have hk' : ContDiffAt ℝ k h x := hh.of_le (by exact_mod_cast hn.le)
    have hpath : ContDiffAt ℝ ω (fun t => path h t x) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    let p := fun t => iteratedFDeriv ℝ c.length (outer k h x t) (path h t x)
      - iteratedFDeriv ℝ c.length id (path h t x)
    let q := fun t (i : Fin c.length) => iteratedFDeriv ℝ (c.partSize i) (path h t) x
    have hp : ContDiffAt ℝ ω p 0 :=
      ((outer_analytic hk' hk).derivatives hpath c.length).sub
        (Family.derivatives (f := fun _ : ℝ => (id : E → E)) (fun _ => contDiffAt_snd)
          hpath c.length)
    have hq : ContDiffAt ℝ ω q 0 := contDiffAt_pi.mpr fun i =>
      path_analytic (hh.of_le (by exact_mod_cast c.partSize_le i))
    have hp₀ : p 0 = 0 := by
      unfold p
      rw [path_zero,id_eq,outer_initial hk h x _ hl,sub_self]
    have hqᵢ (t : ℝ) : q t i = t • iteratedFDeriv ℝ (c.partSize i) h x := by
      unfold q
      rw [path_derivative (hh.of_le (by exact_mod_cast c.partSize_le i)),id_higher hi,zero_add]
    have a := flat_product (c.compAlongOrderedFinpartitionL ℝ E E E)
      hp hq hp₀ i _ hqᵢ
    simp only [p,q,map_sub,ContinuousMultilinearMap.sub_apply,
      OrderedFinpartition.compAlongOrderedFinpartitionL_apply] at a
    exact a
  · have a (t : ℝ) : term x (outer k h x t) (path h t) c = 0 :=
      term_zero c (cut_higher _ _ (lt_of_not_ge hl))
    have b (t : ℝ) : term x id (path h t) c = 0 :=
      term_zero c (id_higher (by omega) _)
    simp_rw [a,b,sub_self]
    exact hasDerivAt_const _ _

#print axioms flat_product
#print axioms large_block
#print axioms term_initial
end ADM.DiffJet
