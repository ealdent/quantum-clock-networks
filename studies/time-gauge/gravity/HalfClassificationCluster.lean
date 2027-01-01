import HalfClassificationKernel
import HalfClassificationWindow

/-!
# A finite spatial test selecting a single Gaussian

The torus is compact. We use exact factorization in disjoint smooth
windows. No limit of spatial separation is assumed. The tests are
polynomials in actual normal operators acting on the ADM seed.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Weight HalfFock HalfFock.Variance
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1500000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Tests u Λ →ₗ[ℂ] E)

inductive LocalTest (b : R) : Tests u Λ → Prop
  | scalar (z : ℂ) : LocalTest b (z • start _)
  | add {p q : Tests u Λ} : LocalTest b p → LocalTest b q → LocalTest b (p+q)
  | act {f : R} {p : Tests u Λ} : b*f = f → LocalTest b p → LocalTest b (normalOp s f p)

theorem LocalTest.reduced {b : R} {p : Tests u Λ} (hp : LocalTest s b p) :
    Window b (reduce s p) := by
  induction hp with
  | scalar z =>
    rw [map_smul,reduce_unit,← lit_mul,mul_one]
    exact .scalar _
  | add _ _ hp hq => rw [map_add]; exact .add hp hq
  | act hf _ ih => rw [normal_image]; exact .step hf ih

def Clusters : Prop := ∀ (b c : R), b*c = 0 →
  ∀ p q, LocalTest s b p → LocalTest s c q →
    state J (OrderTest.times p q) = state J p * state J q

def twice (f : R) : Tests u Λ := normalOp s f (normalOp s f (start _))

theorem twice_local {b f : R} (hf : b*f = f) : LocalTest s b (twice s f) := by
  have e := LocalTest.scalar (s := s) (b := b) 1
  rw [one_smul] at e
  exact .act hf (.act hf e)

theorem twice_reduced (f : R) : reduce s (twice s f) = HalfFock.field f ^ 2 := by
  rw [twice,normal_image,normal_image,reduce_unit,mul_one,sq]

def connected (f g : R) : ℂ :=
  state J (OrderTest.times (twice s f) (twice s g)) -
    state J (twice s f) * state J (twice s g)

def SingleGaussian : Prop := ∃ t : ℝ≥0, ∀ p q : Tests u Λ,
    ⟪J p,J q⟫_ℂ = gaussian t (reduce s p) (reduce s q)

theorem SingleGaussian.clusters (h : SingleGaussian s J) : Clusters s J := by
  obtain ⟨t,ht⟩ := h
  have he (p : Tests u Λ) : state J p = moment (Real.sqrt (t:ℝ)) (reduce s p) := by
    rw [state_apply,ht,gaussian_moment,reduce_unit,show adj 1 = 1 by
      rw [← lit_one,adj_lit,map_one],one_mul]
  intro b c hbc p q hp hq
  rw [he,he,he,OrderTest.times,reduce_mul]
  exact Window.factor _ hbc (hp.reduced s) (hq.reduced s)

variable (hd : SpatialSym s J) (hn : NormalSym s J) (hu : ‖J (start _)‖ = 1)
include hd hn

theorem connected_eq {f g : R} (hf : B f f = 1) (hg : B g g = 1) (hfg : B f g = 0) :
    connected s J f g = ↑(Moments.spread (residual J)) := by
  simp only [connected,state_reduce s J hd,OrderTest.times,reduce_mul,twice_reduced]
  exact Moments.covariance_squares (residual_invariant s J hd) (residual_positive s J hd hn) hf hg hfg

include hu

theorem single_of_pair {f g : R} (hf : B f f = 1) (hg : B g g = 1) (hfg : B f g = 0)
    (he : connected s J f g = 0) :
    ∀ p q : Tests u Λ, ⟪J p,J q⟫_ℂ =
      gaussian ⟨variance J,variance_nonneg s J hd hn hu⟩ (reduce s p) (reduce s q) := by
  rw [connected_eq s J hd hn hf hg hfg,Complex.ofReal_eq_zero] at he
  have e := (Moments.rigidity (residual_invariant s J hd) (residual_positive s J hd hn)
    (residual_one J hu)).2.2.mp he
  intro p q
  rw [gram s J hd hn,e,gaussian_moment]
  rfl

theorem clustering_iff : Clusters s J ↔ SingleGaussian s J := by
  refine ⟨fun h => ?_,fun h => h.clusters s J⟩
  obtain ⟨b,c,f,g,hbc,hf,hg,hff,hgg⟩ := disjoint_units
  refine ⟨_,single_of_pair s J hd hn hu hff hgg (orthogonal hbc hf hg) ?_⟩
  exact sub_eq_zero.mpr (h _ _ hbc _ _ (twice_local s hf) (twice_local s hg))

theorem separated_pair_iff {b c f g : R} (hbc : b*c = 0) (hf : b*f = f) (hg : c*g = g)
    (hff : B f f = 1) (hgg : B g g = 1) :
    connected s J f g = 0 ↔ Clusters s J := by
  refine ⟨fun e => ?_,fun h => sub_eq_zero.mpr
    (h _ _ hbc _ _ (twice_local s hf) (twice_local s hg))⟩
  exact (clustering_iff s J hd hn hu).mpr
    ⟨_,single_of_pair s J hd hn hu hff hgg (orthogonal hbc hf hg) e⟩

#print axioms connected_eq
#print axioms single_of_pair
#print axioms clustering_iff
#print axioms separated_pair_iff
end ADM.Quantum.Half.Classification
