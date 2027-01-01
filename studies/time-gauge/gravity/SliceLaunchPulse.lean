import SliceLaunchMixed
import SliceLaunchJensen

/-! # A shared spatial reading forces an equality of reciprocal averages -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}

def Pulse (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ) (k : Fin 3) : Prop :=
  let J := gen F i₀ P h (regular_one site) (regular_zero site)
  let K := gen F i₀ P h (regular_pulse site (k,false)) (regular_zero site)
  J*K-K*J = raised F i₀ P h (regular_one site) (regular_zero site)
    (regular_pulse site (k,false)) (regular_zero site)

def Exact (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ) : Prop :=
  ∀ {S : Finset X} {N M : X → ℝ} {B C : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C),
  let J := Multi.gen F i₀ P h hn hb
  let K := Multi.gen F i₀ P h hm hc
  J*K-K*J = Multi.raised F i₀ P h hn hb hm hc

theorem Exact.pulse (he : Exact F i₀ P h) (k : Fin 3) : Pulse F i₀ P h k :=
  he _ _ _ _

/-- Test one common inverse component of size m along the k-th axis.
Neither projectivity nor commutation of the candidate weights is assumed. -/
theorem product_test (ht : ∑ i, P i = 1)
    (hm : m ≠ 0) (hu : ∀ i, l (z.2 ((F i).up z (coord k))) = m)
    (hr : ∀ i j, ratio (F j) (F i) z = r i / r j)
    (he : ∀ v : E, (∑ i, ∑ j, (l (z.2 (cross (F j) (F i) z (coord k))):ℂ) • ((P i * P j) v)) =
      ∑ i, (l (z.2 ((F i).up z (coord k))):ℂ) • P i v) : average P r * reciprocal P r = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply smul_right_injective E (Complex.ofReal_ne_zero.mpr hm)
  have hs := he v
  have hc (i j : ι) :
      l (z.2 (cross (F j) (F i) z (coord k))) = (r i / r j) * m := by
    change l (z.2 (ratio (F j) (F i) z • (F j).up z (coord k))) = _
    rw [map_smul,map_smul,hr,hu,smul_eq_mul]
  dsimp only
  rw [average,reciprocal,Finset.sum_mul,ContinuousLinearMap.sum_apply,Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hs.trans ?_)
  · rw [Finset.mul_sum,ContinuousLinearMap.sum_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc,smul_mul_assoc,mul_smul_comm,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,smul_smul,smul_smul,Complex.ofReal_mul,
      Complex.ofReal_div,div_eq_mul_inv]
    congr 1
    ring
  simp only [hu,← Finset.smul_sum,← ContinuousLinearMap.sum_apply,ht]

theorem reciprocal_test (ht : ∑ i, P i = 1) (hh : h ≠ 0) (hz : z ∈ common F)
    (hm : m ≠ 0) (hu : ∀ i, l (z.2 ((F i).up z (coord k))) = m)
    (hr : ∀ i j, ratio (F j) (F i) z = r i / r j)
    (he : Pulse F i₀ P h k) : average P r * reciprocal P r = 1 :=
  product_test ht hm hu hr (fun v => pulse_identity F i₀ P hh hz k he v l)

#print axioms product_test
#print axioms Exact.pulse
#print axioms reciprocal_test

end Ensemble

end ADM.Slice
