import HorizontalGaugeDecode

/-! # Recovering all scalar amplitudes from one matrix profile

The leading Gaussian covariance is needed only for nine linear
coordinates. The resulting conclusion is pathwise for every vector w. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail


variable {ι : Type} [Fintype ι] [DecidableEq ι]

def White (X : ℕ → ι → ℝ) (c : ℝ) : Prop :=
  ∀ i j, Tendsto (avg (fun n => X n i * X n j)) atTop (𝓝 (if i = j then c else 0))

theorem White.linear {X : ℕ → ι → ℝ} {c : ℝ} (h : White X c) (a : ι → ℝ) :
    Tendsto (stat fun n => ∑ i, a i * X n i) atTop (𝓝 (c * ∑ i, (a i)^2)) := by
  let T (i j : ι) (k : ℕ) := a i * a j * avg (fun n => X n i * X n j) k
  have ht : Tendsto (fun k => ∑ i, ∑ j, T i j k) atTop
      (𝓝 (∑ i, ∑ j, a i * a j * (if i = j then c else 0))) :=
    tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
      (h i j).const_mul _))
  have he : (∑ i, ∑ j, a i * a j * (if i = j then c else 0)) = c * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      ring
    · intro j _ hji
      rw [if_neg hji.symm,mul_zero]
    · simp
  rw [he] at ht
  refine ht.congr (fun k => ?_)
  simp only [T,avg,stat,mul_left_comm (a _ * a _) ((↑(2^k:ℕ) : ℝ)⁻¹),← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range (2^k))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pow_two,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

abbrev Entry := Axis × Axis

theorem White.metric {X : ℕ → Entry → ℝ} {c : ℝ} (h : White X (c/4)) (w : V)
    {Y : ℕ → ℝ} (he : Tendsto
      (fun n => Y n - ∑ ij : Entry, Material.coefficient w ij.1 ij.2 * X n ij)
      atTop (𝓝 0)) :
    Tendsto (stat Y) atTop (𝓝 ((Angular.sq w)^2 * c)) := by
  have ht := stable (h.linear (fun ij => Material.coefficient w ij.1 ij.2)) he
  have hm : (∑ ij : Entry, (Material.coefficient w ij.1 ij.2)^2) =
      4 * (Angular.sq w)^2 := by
    rw [Fintype.sum_prod_type]
    exact Material.mass w
  rw [hm,show c/4 * (4 * (Angular.sq w)^2) = (Angular.sq w)^2 * c by ring] at ht
  simpa only [add_sub_cancel] using ht

variable {r : ℕ} {p : Profile r} {F : V → ℝ} {J : Jacobian}

theorem samples_of_white (w : V → V) (hF : ∀ x, Angular.sq (w x) = F x)
    (X : V → V → ℕ → Entry → ℝ)
    (hw : ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
      White (X x v) (p.C (J x v)/4))
    (he : ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
      Tendsto (fun n => tape r F n x v -
        ∑ ij : Entry, Material.coefficient (w x) ij.1 ij.2 * X x v n ij) atTop (𝓝 0)) :
    Samples p J F (tape r F) := by
  filter_upwards [hw,he] with x hx hx'
  filter_upwards [hx,hx'] with v hv hv'
  simpa only [hF] using hv.metric (w x) hv'

#print axioms White.linear
#print axioms White.metric
#print axioms samples_of_white
end Tail
end ADM.MovingGauge.Horizontal
