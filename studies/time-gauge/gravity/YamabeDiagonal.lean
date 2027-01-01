import YamabeStretch

/-! The ADM metric and connection of a product of three coordinate stretches. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

namespace Stretch

def diagonal (s : ℝ) : Tensor R := fun i j => if i = j then factor s i ^ 2 else 0

theorem determinant (s : ℝ) :
    det (diagonal s) = (factor s 0 * (factor s 1 * factor s 2))^2 := by
  simp [det,diagonal,mul_pow]

variable {s : ℝ} (h : ∀ i, Positive (factor s i))

theorem valid (h : ∀ i, Positive (factor s i)) : Admissible (diagonal s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    by_cases e : i = j
    · rw [e]
    · rw [diagonal,diagonal,if_neg e,if_neg (Ne.symm e)]
  · exact pos_pow (h 0) 2
  · simpa [minor₂,diagonal] using pos_mul (pos_pow (h 0) 2) (pos_pow (h 1) 2)
  · unfold Torus.PositiveDet
    rw [determinant]
    exact pos_pow (pos_mul (h 0) (pos_mul (h 1) (h 2))) 2

def sample (h : ∀ i, Positive (factor s i)) : Q := config _ 0 (valid h)

theorem sample_q : (g (sample h)).q = diagonal s := rfl

theorem sample_v : (g (sample h)).v = factor s 0 * (factor s 1 * factor s 2) := by
  apply eval_ext
  intro x
  apply (sq_eq_sq₀ (g_positive _ _).le
    (pos_mul (h 0) (pos_mul (h 1) (h 2)) x).le).mp
  rw [← map_pow,← map_pow,sq,g_square,sample_q,determinant]

theorem inverse_off {i j : I} (e : i ≠ j) : (g (sample h)).b i j = 0 := by
  have a := congrFun (congrFun (g (sample h)).inverse i) j
  rw [act,sample_q,Finset.sum_eq_single j,diagonal,if_pos rfl,delta,if_neg e] at a
  · apply eval_ext
    intro x
    rw [map_zero]
    have eq := congrArg (eval x) a
    rw [map_mul,map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (pos_pow (h j) 2 x).ne'
  · intro b _ hb
    rw [diagonal,if_neg hb,mul_zero]
  · simp

theorem d_sparse (s : ℝ) {a i j : I} (he : ¬(a=i ∧ i=j)) :
    chart.d a (diagonal s i j) = 0 := by
  by_cases e : i = j
  · have ha : a ≠ i := fun ha => he ⟨ha,e⟩
    rw [diagonal,if_pos e,sq,Derivation.leibniz,off_axis s ha,smul_zero,add_zero]
  · rw [diagonal,if_neg e,map_zero]

theorem connection_off {a i j : I} (he : ¬(a=i ∧ i=j)) : (g (sample h)).G a i j = 0 := by
  change levi chart (diagonal s) (g (sample h)).b a i j = 0
  unfold levi
  apply Finset.sum_eq_zero
  intro l _
  by_cases e : a = l
  · subst l
    rw [firstKind,d_sparse s (by exact fun h => he ⟨h.1.symm,h.1.trans h.2⟩),
      d_sparse s (by exact fun h => he ⟨h.2,(h.1.trans h.2).symm⟩),d_sparse s he,
      add_zero,sub_zero,mul_zero,mul_zero]
  · rw [inverse_off h e,zero_mul]

#print axioms sample_v
#print axioms inverse_off
#print axioms connection_off
end Stretch
end ADM.Quantum.Yamabe
