import GowdyProductSlot
import GowdyProductLocal

/-! # Site averages and the subspace with a vacuum tail -/
noncomputable section
namespace ADM.Gowdy.Product
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Place the same one-site unitary at index `n`. -/
def one (h : Vacuum H) (W : Op H) (n : ℕ) : Op (Space h) := site h n W

def mean (h : Vacuum H) (W : Op H) (N : ℕ) (x : Space h) : Space h :=
  (N:ℂ)⁻¹ • ∑ n ∈ Finset.range N, one h W n x

/-- The state belongs to the vacuum line in every slot from `M` onward.
This formulation also applies to entangled states in the completed product. -/
def TailVacuum (h : Vacuum H) (M : ℕ) (x : Space h) : Prop :=
  ∀ n ≥ M, one h (mirror h.val) n x = x

theorem tail_of_word {h : Vacuum H} (f : Word h) {M : ℕ}
    (hf : ∀ n ≥ M, f.val n = h.val) : TailVacuum h M (ket f) := by
  intro n hn
  rw [one,← slot_self f n,site_slot,hf n hn,mirror_apply _ h.property,
    vacuum_inner,mul_one,two_smul,add_sub_cancel_right]

theorem tail_of_formal {h : Vacuum H} (x : Formal h) :
    TailVacuum h (x.support.sup level) (embed h x) := by
  intro n hn
  rw [embed_sum,map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [map_smul,tail_of_word f (after_level f) n ((Finset.le_sup (f := level) hf).trans hn)]

theorem vacuum_coefficient_le (h : Vacuum H) (W : Op H) : ‖⟪h.val,W h.val⟫_ℂ‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [W.norm_map,h.property,one_mul]

theorem mean_le (h : Vacuum H) (W : Op H) (N : ℕ) (x : Space h) :
    ‖mean h W N x‖ ≤ ‖x‖ := by
  by_cases hN : N = 0
  · simp [mean,hN]
  rw [mean,norm_smul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [LinearIsometryEquiv.norm_map,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN : (N:ℝ) ≠ 0)]

theorem mean_dist (h : Vacuum H) (W : Op H) (N : ℕ) (x y : Space h) :
    dist (mean h W N x) (mean h W N y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,mean,mean,← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [← map_sub]
  exact mean_le h W N (x-y)

#print axioms one
#print axioms mean
#print axioms TailVacuum
#print axioms tail_of_word
#print axioms tail_of_formal
#print axioms vacuum_coefficient_le
#print axioms mean_le
#print axioms mean_dist

end ADM.Gowdy.Product
