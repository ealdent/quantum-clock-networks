import HorizontalGaugePolar

/-! # Primitive form tests force the full polynomial product rule -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

namespace Primitive

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Submodule ℂ (State μ)} {K : D →ₗ[ℂ] State μ}
    {f g a b : Ω → ℝ}

theorem Weak.plus (p : Weak K f a) (q : Weak K g b) : Weak K (f+g) (a+b) where
  ok x y := by
    simp only [Pi.add_apply,add_mul]
    exact (p.ok x y).add (q.ok x y)
  test x := by
    obtain ⟨y,hy,he⟩ := p.test x
    obtain ⟨v,hv,hf⟩ := q.test x
    refine ⟨y+v,?_,?_⟩
    · filter_upwards [hy,hv,Lp.coeFn_add y.val v.val] with z hz hw hl
      change (y.val+v.val) z = _
      simp only [hl,Pi.add_apply,hz,hw,Complex.ofReal_add,add_mul]
    · simp only [Submodule.coe_add,inner_add_right,Complex.add_re,he,hf,Pi.add_apply,add_mul]
      rw [integral_add (p.ok x x) (q.ok x x)]

theorem Weak.reweight (p : Weak K f a) (x y u : D) (hu : ActsOn y.val u.val g) :
    Integrable (fun z => (a*g) z * overlap x.val y.val z) μ ∧
    (∫ z, (a*g) z * overlap x.val y.val z ∂μ) =
      ∫ z, a z * overlap x.val u.val z ∂μ := by
  have hh : (fun z => (a*g) z * overlap x.val y.val z) =ᵐ[μ]
      fun z => a z * overlap x.val u.val z := by
    filter_upwards [pair hu x.val] with z hz
    rw [Pi.mul_apply,hz,mul_assoc]
  exact ⟨(p.ok x u).congr hh.symm,integral_congr_ae hh⟩

theorem Weak.times (p : Weak K f a) (q : Weak K g b) (hs : Skew K) :
    Weak K (f*g) (a*g+f*b) where
  ok x y := by
    obtain ⟨u,hu,_⟩ := p.test y
    obtain ⟨v,hv,_⟩ := q.test y
    rw [mul_comm f b]
    simp only [Pi.add_apply,add_mul]
    exact (p.reweight x y v hv).1.add (q.reweight x y u hu).1
  test x := by
    obtain ⟨u,hu,_⟩ := p.test x
    obtain ⟨v,hv,_⟩ := q.test x
    obtain ⟨w,hw,_⟩ := p.test v
    obtain ⟨t,ht,_⟩ := q.test u
    have hu' := through hv hw
    have hv' := through hu ht
    rw [mul_comm g f] at hv'
    have eq := unique hu' hv'
    refine ⟨w,hu',?_⟩
    have h₁ := p.polarize hu hw
    have h₂ := q.polarize hv ht
    have ha := p.reweight x x v hv
    have hb := q.reweight x x u hu
    rw [mul_comm f b]
    simp only [Pi.add_apply,add_mul]
    rw [integral_add ha.1 hb.1,ha.2,hb.2]
    rw [← eq] at h₂
    linarith only [h₁,h₂,hs u v]

theorem number (hs : Skew K) (c : ℝ) : Weak K (fun _ => c) 0 where
  ok x y := by simp
  test x := by
    have hh : (⟪K x,x.val⟫_ℂ).re = 0 := by linarith only [hs x x]
    refine ⟨(c:ℂ) • x,?_,?_⟩
    · filter_upwards [Lp.coeFn_smul (c:ℂ) x.val] with z hz
      exact hz
    · rw [Submodule.coe_smul_of_tower,inner_smul_right]
      simp [hh]

theorem induction (e : Experiment μ) (hs : Skew K) (k : ℕ)
    (h : ∀ i : Slot, Weak K (fun z => e.sample k z i) (fun z => e.velocity k z i))
    (P : Expr) : Weak K (e.trial k P) (e.response k P) := by
  induction P with
  | number c => exact number hs c
  | slot i => exact h i
  | plus p q hp hq => exact hp.plus hq
  | times p q hp hq => exact hp.times hq hs

theorem no_slots (e : Experiment μ) (hs : Skew K) (x : D) (hx : x.val ≠ 0) :
    ¬ ∀ (k : ℕ) (i : Slot), Weak K (fun z => e.sample k z i) (fun z => e.velocity k z i) := by
  intro h
  have hn : 0 ≤ᵐ[μ] overlap x.val x.val := by
    rw [overlap_self]
    exact Eventually.of_forall fun _ => sq_nonneg _
  apply e.no_polynomial (overlap_integrable (K x) x.val) (overlap_integrable x.val x.val) hn
    (overlap_nonzero _ hx)
  intro k P
  obtain ⟨y,hy,he⟩ := (induction e hs k (h k) P).test x
  exact (hy.equals (K x)).2.trans he

#print axioms Weak.times
#print axioms no_slots
end Primitive
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
