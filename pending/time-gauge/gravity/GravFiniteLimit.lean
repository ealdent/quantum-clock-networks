import GravFiniteClosure

/-! # Every weak limit still acts only by multiplication in the gravitational coordinate -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

theorem persists {E : Type*} [NormedAddCommGroup E]
    {P : ℝ → E → E → Prop}
    (closed : ∀ t (a b : ℕ → E) (x y : E), Tendsto a atTop (𝓝 x) →
      Tendsto b atTop (𝓝 y) → (∀ i, P t (a i) (b i)) → P t x y)
    {a b : ℕ → Lp E 2 μ} {x y : Lp E 2 μ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (h : ∀ i, ∀ᵐ t ∂μ, P t (a i t) (b i t)) : ∀ᵐ t ∂μ, P t (x t) (y t) := by
  obtain ⟨f,hf,ef⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨g,hg,eg⟩ := (tendstoInMeasure_of_tendsto_Lp (hb.comp hf.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ef,eg,ae_all_iff.mpr h] with t ht hu he
  exact closed t _ _ _ _ (ht.comp hg.tendsto_atTop) hu (fun i => he (f (g i)))

theorem product_closed (p : Bivariate) {f : ℕ → Bivariate} {x y : Space}
    (hx : Tendsto (fun n => J (f n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => J (f n * p)) atTop (𝓝 y)) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, y t w = x t w * (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  apply persists (E:=Weighted) (P := fun t x y => ∀ᵐ w : ℝ ∂μ, y w = x w * (p.eval (C (w:ℂ))).eval (t:ℂ))
    _ hx hy
  · intro n
    filter_upwards [J_eval (f n),J_eval (f n*p)] with t a b
    filter_upwards [a,b] with w c d
    rw [d,c,eval_mul,eval_mul]
  · intro t a b x y hx hy
    refine persists (E:=ℂ) (P:=fun w x y => y = x * (p.eval (C (w:ℂ))).eval (t:ℂ))
      ?_ hx hy
    intro w c d u v hu hv hh
    exact tendsto_nhds_unique hv ((hu.mul_const _).congr (fun i => (hh i).symm))

theorem independent (q : ℂ[X]) : ∀ᵐ t ∂μ, J (gravityOnly q) t = WJ q := by
  have e : J (gravityOnly q) = tensor (WJ 1) (WJ q) := by
    simpa only [map_one,one_mul,gravityOnly] using J_product 1 q
  rw [e]
  filter_upwards [tensor_ae (WJ 1) (WJ q),WJ_ae 1] with t h k
  rw [h,k,eval_one,one_smul]

theorem independent_closed {q : ℕ → ℂ[X]} {x : Space}
    (h : Tendsto (fun n => J (gravityOnly (q n))) atTop (𝓝 x)) :
    ∃ g : Weighted, ∀ᵐ t ∂μ, x t = g := by
  obtain ⟨f,_,ef⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have u : ∀ᵐ t ∂μ, Tendsto (fun n => WJ (q (f n))) atTop (𝓝 (x t)) := by
    filter_upwards [ef,ae_all_iff.mpr (fun n => independent (q n))] with t ht hu
    exact ht.congr (fun n => hu _)
  obtain ⟨t,ht⟩ := u.exists
  exact ⟨x t,u.mono (fun _ hv => tendsto_nhds_unique hv ht)⟩

variable {u : Interaction} {r : Critical u} {ι : Type*} {l : Filter ι} [l.NeBot]
  {A : ι → Operator u} {V : Bivariate → Space}

theorem Limit.multiplier (h : Limit u r l A V) :
    ∃ g : Weighted, ∀ p : Bivariate, ∀ᵐ t ∂μ, ∀ᵐ w ∂μ,
      V p t w = g w * (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  obtain ⟨_,h1,_⟩ := h.approx 1
  obtain ⟨g,hg⟩ := independent_closed h1
  refine ⟨g,fun p => ?_⟩
  obtain ⟨q,hq,hp⟩ := h.approx p
  filter_upwards [hg,product_closed p hq hp] with t e k
  rwa [e] at k
#print axioms persists
#print axioms product_closed
#print axioms independent
#print axioms independent_closed
#print axioms Limit.multiplier
end ADM.Quantum.GravJoint.Local
