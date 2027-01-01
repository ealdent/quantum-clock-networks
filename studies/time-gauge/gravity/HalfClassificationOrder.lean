import HalfClassificationKernel
import HalfClassificationRay

/-!
# Algebraic-square positivity and actual ADM pointwise order

A simple zero of the effective potential suffices for every symmetric
realization to preserve the actual order. A nonnegative potential
forces the zero-variance realization if it preserves that order. With
a uniform positive lower bound even the point realization fails.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Wheeler HJ Weight HalfFock
open scoped ComplexConjugate InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1500000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Tests u Λ →ₗ[ℂ] E)

theorem point_ordered (z : Q) (hz : region.read z (effective u Λ).val = 0) :
    OrderPositive (Dual.point s) := by
  intro p hp
  have e := Ray.test_nonnegative s z hz 0 hp
  rw [Ray.profile_zero] at e
  exact e

theorem ordered_vector (h : OrderPositive (state J)) (q : Tests u Λ) {p : Tests u Λ}
    (hp : OrderTest.Pointwise p) :
    OrderTest.Nonneg (state J (OrderTest.times (OrderTest.square q) p)) := by
  apply h
  intro z
  obtain ⟨r,hr,he⟩ := hp z
  rw [OrderTest.times_val,OrderTest.square_val,he,← Complex.ofReal_mul]
  exact ⟨_,mul_nonneg (sq_nonneg _) hr,rfl⟩

variable (hd : SpatialSym s J) (hn : NormalSym s J) (hu : ‖J (start _)‖ = 1)

section Order
include hd hn

theorem residual_nonnegative (p : P) (hp : ∀ f, OrderTest.Nonneg (p.val f)) :
    OrderTest.Nonneg (residual J p) := by
  have hs : adj p = p := by
    apply HalfFock.ext
    intro f
    obtain ⟨c,_,hc⟩ := hp f
    change conj (p.val f) = p.val f
    rw [hc,Complex.conj_ofReal]
  have he : conj (residual J p) = residual J p := by
    calc
      _ = ⟪viaSection J p,viaSection J 1⟫_ℂ := by
        rw [residual_apply,section_unit,inner_conj_symm]
      _ = _ := by rw [by_section s J hd hn,hs,mul_one]
  refine ⟨(residual J p).re,residual_ordered s J hd hn p ?_,
    Complex.ext rfl (Complex.conj_eq_iff_im.mp he)⟩
  intro f
  obtain ⟨c,hc,he⟩ := hp f
  rwa [he,Complex.ofReal_re]

theorem order_of_regular_zero (z : Q) (hz : region.read z (effective u Λ).val = 0)
    (hs : ∀ x, eval x (region.read z (effective u Λ).slope) ≠ 0) :
    OrderPositive (state J) := by
  intro p hp
  rw [state_reduce s J hd]
  apply residual_nonnegative s J hd hn
  intro f
  obtain ⟨w,rfl⟩ := Ray.profile_onto z hs f
  exact Ray.test_nonnegative s z hz w hp

include hu

theorem order_of_zero_variance (z : Q) (hz : region.read z (effective u Λ).val = 0)
    (hv : variance J = 0) : OrderPositive (state J) := by
  intro p hp
  rw [state_reduce s J hd,origin_of_zero s J hd hn hu hv]
  exact point_ordered s z hz p hp

private theorem second : residual J (HalfFock.field 1 ^ 2) = (variance J : ℂ) := by
  have e := transition s J hd hn hu 1 1
  rw [Variance.unit_B,mul_one,gram s J hd hn,normal_image,reduce_unit,mul_one,adj_field,← sq] at e
  exact e

theorem order_witness_value :
    state J (orderInput (effective u Λ)) = -2 * (variance J : ℂ) := by
  have e := orderInput_image (effective u Λ) (reduce s) (reduce_unit s)
    ((Relates.high s (a := generator (effective u Λ) 1) rfl).eq _) (reduce_mul s)
  have hi := residual_invariant s J hd
  have h3 : residual J (HalfFock.field 1 ^ 3) = 0 := hi.odd 1
  have h1 : residual J (HalfFock.field 1) = 0 := by simpa using hi.odd 0
  have he : orderWitness = HalfFock.field 1 ^ 3 -
      (2:ℂ) • (HalfFock.field 1 ^ 2) + HalfFock.field 1 := by
    rw [orderWitness,show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
    ring
  rw [state_reduce s J hd,e,he,map_add,map_sub,map_smul,h3,h1,second s J hd hn hu,smul_eq_mul]
  ring

theorem zero_variance_of_order (he : ∀ z x, 0 ≤ eval x (region.read z (effective u Λ).val))
    (h : OrderPositive (state J)) : variance J = 0 := by
  obtain ⟨c,hc,hv⟩ := h _ (orderInput_nonneg _ he)
  rw [order_witness_value s J hd hn hu] at hv
  have e := congrArg Complex.re hv
  norm_num at e
  linarith [variance_nonneg s J hd hn hu]

theorem order_at_nonnegative_zero (he : ∀ z x, 0 ≤ eval x (region.read z (effective u Λ).val))
    (z : Q) (hz : region.read z (effective u Λ).val = 0) :
    OrderPositive (state J) ↔ variance J = 0 :=
  ⟨zero_variance_of_order s J hd hn hu he,order_of_zero_variance s J hd hn hu z hz⟩

end Order

private theorem avg_nonnegative (f : R) (hf : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases he : ∃ x, 0 < eval x f
  · obtain ⟨x,hx⟩ := he
    exact (avg_pos_of_point _ hf _ hx).le
  push_neg at he
  have h0 : f = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (he x) (hf x)
  rw [h0,map_zero]

theorem factor_low : Low factor := ⟨-3/4,by norm_num,pure_factor.toEigen⟩

/-- The pointwise expression is √v E + c/√v − 2c, integrated once. -/
def gapTest (v : Interaction) (c : ℝ) : Half.Space v :=
  Weight.insert (generator_allowed v 1) (start _) +
    (c:ℂ) • Weight.insert (Or.inl factor_low) (start _) +
      ((-2*c:ℝ):ℂ) • start _

theorem gap_value (v : Interaction) (c : ℝ) (z : Q) :
    (gapTest v c).val.val z =
      ((avg (region.read z (generator v 1) + c • region.read z factor + (-2*c) • (1:R)) : ℝ) : ℂ) := by
  simp only [gapTest,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    insert_val,mult_apply,start,seed_apply,smul_eq_mul,mul_one]
  rw [map_add,map_add,map_smul,map_smul,avg_one,smul_eq_mul,smul_eq_mul,mul_one,
    Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

theorem gap_pointwise {v : Interaction} {c : ℝ} (hc : 0 < c)
    (hv : ∀ z x, c ≤ eval x (region.read z v.val)) : OrderTest.Pointwise (gapTest v c) := by
  intro z
  refine ⟨_,?_,gap_value v c z⟩
  apply avg_nonnegative
  intro x
  have h := congrArg (fun a => eval x (region.read z a)) factor_half
  simp only [map_mul,map_one] at h
  rw [map_add,map_add,map_smul,map_smul,map_one,smul_eq_mul,smul_eq_mul,mul_one,
    generator,smearedHalf_one,map_mul,map_mul]
  apply nonneg_of_mul_nonneg_left _ (factor_pos z x)
  have e := mul_nonneg hc.le (sq_nonneg (eval x (region.read z factor) - 1))
  have k := hv z x
  nlinarith only [e,k,congrArg (fun y => y * eval x (region.read z v.val)) h]

include hd hu in
theorem no_order_of_gap {c : ℝ} (hc : 0 < c)
    (he : ∀ z x, c ≤ eval x (region.read z (effective u Λ).val)) :
    ¬ OrderPositive (state J) := by
  intro ho
  obtain ⟨a,ha,h⟩ := ho _ (gap_pointwise hc he)
  have h1 := residual_one J hu
  have ht : residual J (HalfFock.field 1) = 0 := by
    simpa using (residual_invariant s J hd).odd 0
  rw [state_reduce s J hd,gapTest,map_add (reduce s),map_add (reduce s),
    map_smul (reduce s),map_smul (reduce s),reduce_high s _ (f := 1) rfl,reduce_unit,mul_one,reduce_low s factor_low,
    smul_zero,add_zero,map_add,map_smul,h1,ht,zero_add,smul_eq_mul,mul_one,
    Complex.ofReal_inj] at h
  linarith

#print axioms point_ordered
#print axioms order_of_regular_zero
#print axioms order_at_nonnegative_zero
#print axioms gap_pointwise
#print axioms no_order_of_gap
end ADM.Quantum.Half.Classification
