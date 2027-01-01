import TorusStaticRicLinear

/-! # The double derivative formula for a constant anisotropic background -/
noncomputable section
namespace ADM.Quantum.TorusStaticRic
open TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1000000

private abbrev Four := I × I × I × I

private theorem reindex (e : Four ≃ Four) (A B : I → I → Tensor R)
    (h : ∀ i j k l, A i j k l =
      (fun p : Four => B p.1 p.2.1 p.2.2.1 p.2.2.2) (e (i,j,k,l))) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, B i j k l := by
  simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
    (fun p => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => B p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun ⟨i,j,k,l⟩ => h i j k l)

/-- The two mixed contractions coincide. Both trace terms also coincide. -/
private theorem contraction {b : Tensor R} (hb : Sym b) (H : I → I → Tensor R) :
    (∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l *
      ((H k j l i - H k l i j) - (H i j l k - H i l j k))) =
      2 * ∑ i, ∑ j, ∑ k, ∑ l, (b i k * b j l - b i j * b k l) * H i j k l := by
  have h₁ : (∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H k j l i) =
      ∑ i, ∑ j, ∑ k, ∑ l, b i k * b j l * H i j k l := by
    refine reindex ⟨fun ⟨i,j,k,l⟩ => (k,j,l,i),fun ⟨i,j,k,l⟩ => (l,j,i,k),
      fun ⟨_,_,_,_⟩ => rfl,fun ⟨_,_,_,_⟩ => rfl⟩ _ _ ?_
    intro i j k l
    change b i j * b k l * H k j l i = b k l * b j i * H k j l i
    rw [hb j i,mul_comm (b i j)]
  have h₂ : (∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H k l i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H i j k l := by
    refine reindex ⟨fun ⟨i,j,k,l⟩ => (k,l,i,j),fun ⟨i,j,k,l⟩ => (k,l,i,j),
      fun ⟨_,_,_,_⟩ => rfl,fun ⟨_,_,_,_⟩ => rfl⟩ _ _ ?_
    intro i j k l
    exact congrArg (· * H k l i j) (mul_comm (b i j) (b k l))
  have h₃ : (∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H i j l k) =
      ∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H i j k l := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hb l k]
  have h₄ : (∑ i, ∑ j, ∑ k, ∑ l, b i j * b k l * H i l j k) =
      ∑ i, ∑ j, ∑ k, ∑ l, b i k * b j l * H i j k l := by
    refine reindex ⟨fun ⟨i,j,k,l⟩ => (i,l,j,k),fun ⟨i,j,k,l⟩ => (i,k,l,j),
      fun ⟨_,_,_,_⟩ => rfl,fun ⟨_,_,_,_⟩ => rfl⟩ _ _ ?_
    intro i j k l
    change b i j * b k l * H i l j k = b i j * b l k * H i l j k
    rw [hb l k]
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  rw [h₁,h₂,h₃,h₄]
  ring

private theorem d_levi {w : Q} (hq : ∀ i j k, chart.d k ((g w).q i j) = 0)
    (X : Tensor R) (a k i j : I) :
    chart.d a (levi chart X (g w).b k i j) =
      ∑ l, (g w).b k l * (half R * (chart.d a (chart.d i (X l j)) +
        chart.d a (chart.d j (X l i)) - chart.d a (chart.d l (X i j)))) := by
  simp only [levi,firstKind,map_sum,Derivation.leibniz,smul_eq_mul,inverse_constant hq,
    d_half,mul_zero,add_zero,map_sub,map_add]

/-- Constant-coefficient curvature density, with the volume factor and
the two inverse metric factors kept explicit. -/
theorem variation_hessian (w : Q) (X : Tensor R)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) :
    variation w X = (g w).v * ∑ i, ∑ j, ∑ k, ∑ l,
      ((g w).b i k * (g w).b j l - (g w).b i j * (g w).b k l) *
        chart.d i (chart.d j (X k l)) := by
  let H : I → I → Tensor R := fun i j => dT chart i (dT chart j X)
  have e : variation w X = (g w).v * (half R *
      ∑ i, ∑ j, ∑ k, ∑ l, (g w).b i j * (g w).b k l *
        ((H k j l i - H k l i j) - (H i j l k - H i l j k))) := by
    simp only [variation,pair,Metric.dens,Pi.smul_apply,smul_eq_mul,ricciChange_zero_apply,
      d_levi hq,← sum_sub_distrib,mul_sum,H,dT]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [chart.commute k i (X l j)]
    ring
  rw [e,contraction (g w).sb H,← mul_assoc (half R),mul_comm (half R),two_half,one_mul]
  rfl

#print axioms variation_hessian
end ADM.Quantum.TorusStaticRic
