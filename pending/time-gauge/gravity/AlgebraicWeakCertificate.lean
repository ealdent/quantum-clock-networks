import AlgebraicWeakDiagonal

/-! # Finite reconstruction, independent of the pairing

A finite set of real diagonal defects controls any specified entry of
*every* pairing simultaneously, even when the pairing changes with
the cutoff. Separation here is purely algebraic.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

abbrev Form (σ : ℂ →+* ℂ) := Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ

structure Test where
  N : R
  M : R
  p : Wave
  hn : Forward N
  hm : Forward M

def Test.read {σ : ℂ →+* ℂ} (t : Test) (F : Form σ) : ℝ :=
  (target F t.N t.M t.p t.p).re

private def complexify {α : Type} (L : (α → ℝ) →ₗ[ℝ] ℝ) : (α → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨L (fun a => (f a).re), L (fun a => (f a).im)⟩
  map_add' f g := by
    apply Complex.ext
    · exact L.map_add (fun a => (f a).re) (fun a => (g a).re)
    · exact L.map_add (fun a => (f a).im) (fun a => (g a).im)
  map_smul' c f := by
    let r := fun a => (f a).re
    let s := fun a => (f a).im
    apply Complex.ext
    · change L (c.re • r - c.im • s) = c.re * L r - c.im * L s
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    · change L (c.re • s + c.im • r) = c.re * L s + c.im * L r
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

variable {σ : ℂ →+* ℂ}

private def combine (L : (Form σ → ℝ) →ₗ[ℝ] ℝ) : Form σ where
  toFun p :=
    { toFun := fun q => complexify L (fun F => F p q)
      map_add' := fun q r => by
        rw [← map_add]
        exact congrArg (complexify L) (funext fun F => (F p).map_add q r)
      map_smul' := fun c q => by
        rw [RingHom.id_apply,← map_smul]
        exact congrArg (complexify L) (funext fun F => (F p).map_smul c q) }
  map_add' p r := by
    apply LinearMap.ext
    intro q
    change complexify L (fun F => F (p+r) q) =
      complexify L (fun F => F p q) + complexify L (fun F => F r q)
    rw [← map_add]
    exact congrArg (complexify L) (funext fun F => LinearMap.congr_fun (F.map_add p r) q)
  map_smul' c p := by
    apply LinearMap.ext
    intro q
    change complexify L (fun F => F (c • p) q) = σ c • complexify L (fun F => F p q)
    rw [← map_smul]
    exact congrArg (complexify L) (funext fun F => LinearMap.congr_fun (F.map_smul' c p) q)

private theorem read_combine (L : (Form σ → ℝ) →ₗ[ℝ] ℝ) (t : Test) :
    t.read (combine L) = L t.read := by
  change (Complex.I • complexify L (fun F => F t.p (S t.N t.M t.p))).re = _
  rw [← map_smul]
  rfl

private def tests (σ : ℂ →+* ℂ) : Submodule ℝ (Form σ → ℝ) :=
  Submodule.span ℝ (Set.range (Test.read (σ := σ)))

private theorem test_total (L : (Form σ → ℝ) →ₗ[ℝ] ℝ)
    (h : tests σ ≤ LinearMap.ker L) : combine L = 0 := by
  apply dissipative_zero
  intro N M hn hm p
  let t := Test.mk N M p hn hm
  change t.read (combine L) ≤ 0
  rw [read_combine]
  exact (show L t.read = 0 from h (Submodule.subset_span ⟨t,rfl⟩)).le

private theorem span_part (p q : Wave) (part : ℂ → ℝ)
    (h : ∀ L : (Form σ → ℝ) →ₗ[ℝ] ℝ,
      L (fun F => part (F p q)) = part (combine L p q)) (h₀ : part 0 = 0) :
    (fun F => part (F p q)) ∈ tests σ := by
  by_contra hn
  obtain ⟨L,he,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  apply he
  rw [h,test_total L hk]
  exact h₀

private theorem finite_rep {g : Form σ → ℝ} (hg : g ∈ tests σ) :
    ∃ a : Test →₀ ℝ, ∀ (s : Finset Test), a.support ⊆ s → ∀ F : Form σ,
      g F = ∑ t ∈ s, a t * t.read F := by
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨a,fun s hs F => ?_⟩
  rw [← ha,Finsupp.sum,Finset.sum_apply]
  refine Finset.sum_subset hs fun t _ ht => ?_
  rw [Finsupp.notMem_support_iff.mp ht,zero_smul,Pi.zero_apply]

/-- A fixed complex linear combination of real diagonal tests recovers
the desired pairing evaluation exactly. No cutoff enters the coefficients. -/
theorem certificate (σ : ℂ →+* ℂ) (p q : Wave) :
    ∃ (s : Finset Test) (a : Test → ℂ), ∀ F : Form σ,
      F p q = ∑ t ∈ s, a t * (t.read F : ℂ) := by
  classical
  obtain ⟨b,hb⟩ := finite_rep (span_part (σ := σ) p q Complex.re (fun _ => rfl) rfl)
  obtain ⟨c,hc⟩ := finite_rep (span_part (σ := σ) p q Complex.im (fun _ => rfl) rfl)
  let s := b.support ∪ c.support
  refine ⟨s,fun t => ⟨b t,c t⟩,fun F => ?_⟩
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] using (hb s Finset.subset_union_left F)
  · simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add] using (hc s Finset.subset_union_right F)

#print axioms certificate
end ADM.Quantum.Algebraic.Weak
