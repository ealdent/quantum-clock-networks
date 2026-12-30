import LatticeGaugeStrain

/-! # Eliminating transverse tensors from the metric equation -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


theorem positive {f : R} (h : ∀ x, 0 ≤ eval x f) : 0 ≤ avg f := by
  by_cases hf : f = 0
  · rw [hf,map_zero]
  obtain ⟨x,hx⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! e
    exact hf (eval_ext (fun x => by rw [e,map_zero]))
  exact (avg_pos_of_point f h x (lt_of_le_of_ne (h x) (Ne.symm hx))).le

theorem compare {f g : R} (h : ∀ x, eval x f ≤ eval x g) : avg f ≤ avg g := by
  rw [← sub_nonneg,← map_sub]
  exact positive (fun x => by rw [map_sub]; exact sub_nonneg.mpr (h x))

theorem square (f : R) : 0 ≤ avg (f^2) :=
  positive fun x => by rw [map_pow]; exact sq_nonneg _

theorem normSq (A : Tensor R) : 0 ≤ avg (pair A A) := by
  refine positive fun x => ?_
  simp only [pair,map_sum,map_mul]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem orthogonal {T : Tensor R} (hT : Transverse T) (X : Vec R) :
    avg (pair T (strain X)) = 0 := by
  have h : avg (pair T (jac X)) = 0 := by
    simp only [pair,jac,map_sum,parts]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : ∑ i, chart.d i (T i j) = 0 := congrFun hT.div j
    rw [Finset.sum_neg_distrib,← map_sum,← Finset.sum_mul,he,zero_mul,map_zero,neg_zero]
  rw [strain_eq,pair_add,pair_transpose,sym_transpose hT.sym,map_add,h,zero_add]

theorem orthogonal_trace {T : Tensor R} (hT : Transverse T) (f : R) :
    pair T (f • delta) = 0 := by
  rw [pair_mul,pair_comm,hT.trace,mul_zero]

theorem expand (A B : Tensor R) : pair (A-B) (A-B) =
    pair A A + pair B B - 2 * pair A B := by
  rw [pair_sub,pair_comm (A-B) A,pair_comm (A-B) B,pair_sub,pair_sub,pair_comm B A]
  ring

theorem discard {T : Tensor R} (hT : Transverse T) (X : Vec R) (f : R) :
    avg (pair (f • delta - strain X) (f • delta - strain X)) ≤
    avg (pair (f • delta - strain X - T) (f • delta - strain X - T)) := by
  rw [expand _ T,pair_comm (f • delta - strain X) T,pair_sub T,orthogonal_trace hT,two_mul,map_sub,map_add,map_add,
    map_sub,map_zero,orthogonal hT]
  linarith [normSq T]

#print axioms normSq
#print axioms orthogonal
#print axioms discard

end ADM.Quantum.LatticeGauge
