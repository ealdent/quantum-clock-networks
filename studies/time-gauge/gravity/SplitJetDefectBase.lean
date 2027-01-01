import SplitThreeBetaGrid
import SplitNodeShift

/-! # A point-supported first jet measures the full mixed momentum tensor -/
noncomputable section
namespace ADM.Split.JetDefect
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Three Three.BetaTest
variable {n : ℕ} {z : Raw n} {X : Vec R} {i a : I}

theorem value (z : Raw n) (x : Cell n) (f : R) :
    read z x (.coeff f) = sample n f x := rfl

theorem metric (z : Raw n) (x : Cell n) (a j : I) :
    read z x (moved a j) = metricAt z (movedSite x) a j := by
  rw [read_moved]
  simp only [q,symField,read_mul,read_half,read_add,id_eq,read_letter,metricAt]

theorem metrical (z : Raw n) (x : Cell n) : Sym (metricAt z x) := by
  intro i j
  rw [metricAt, metricAt, add_comm]

theorem moment (z : Raw n) (x : Cell n) : Sym (momentumAt z x) := by
  intro i j
  rw [momentumAt,momentumAt,add_comm]

theorem kills (g P : Tensor ℝ) (hg : det g ≠ 0) (hp : act g P = 0) : P = 0 := by
  have h := congrArg (act (transpose (cof g))) hp
  rw [←act_assoc,adjugate,scale_act,delta_act,ADM.act_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hg

theorem test (x : Cell n) (z : Raw n) (a i : I)
    (hX : ∀ k, sample n (X k) x = 0)
    (hD : ∀ k j, sample n (chart.d j (X k)) x = if k = a ∧ j = i then 1 else 0) :
    read z x (SplitADM.shift X) = 2 * act (metricAt z (movedSite x)) (momentumAt z x) a i := by
  have he (j l : I) :
      (∑ k, (sample n (X k) x * read z x (movedD k j l) +
        metricAt z (movedSite x) k l * sample n (chart.d j (X k)) x +
        metricAt z (movedSite x) j k * sample n (chart.d l (X k)) x)) =
      (if j = i then metricAt z (movedSite x) a l else 0) +
      (if l = i then metricAt z (movedSite x) a j else 0) := by
    simp only [hX,zero_mul,zero_add,hD,Finset.sum_add_distrib]
    by_cases hj : j = i <;> by_cases hl : l = i <;>
      simp [hj,hl] <;> rw [metrical z (movedSite x) a]
  simp only [SplitADM.shift,pairE,read_total,read_mul,read_p,read_add,value,metric,he]
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,ADM.act]
  rw [two_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',mem_univ,↓reduceIte]
    exact Finset.sum_congr rfl fun j _ => by rw [moment z x i j,mul_comm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

#print axioms value
#print axioms metric
#print axioms metrical
#print axioms moment
#print axioms kills
#print axioms test

end ADM.Split.JetDefect
