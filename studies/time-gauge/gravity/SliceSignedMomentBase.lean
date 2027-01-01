import SliceEndpointSupport

/-! # Moments at a supported endpoint of a compact band -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a w : C(Ω,ℝ)}

structure Peak (m : Mean Ω) (a : C(Ω,ℝ)) : Prop where
  pos : ∀ ξ, 0 < a ξ
  le : ∀ ξ, a ξ ≤ 1
  attained : ∃ ξ ∈ m.support, a ξ = 1

def M (m : Mean Ω) (a : C(Ω,ℝ)) (n : ℕ) : ℝ := m.avg (a^n)

def Y (m : Mean Ω) (a w : C(Ω,ℝ)) (n : ℕ) : ℝ := m.avg (w*a^n)

def j (m : Mean Ω) (a w : C(Ω,ℝ)) (n : ℕ) : ℝ :=
  ((n:ℝ)+1) * Y m a w n

namespace Peak
variable (p : Peak m a)
include p

theorem M_pos (n : ℕ) : 0 < M m a n := by
  obtain ⟨ξ,hξ,he⟩ := p.attained
  exact m.strict (f:=a^n) (fun η => by
    rw [ContinuousMap.pow_apply]; exact (pow_pos (p.pos η) _).le)
    hξ (by simp [he])

theorem M_anti : Antitone (M m a) := by
  intro i k hik
  apply m.mono (f:=a^k) (g:=a^i)
  intro ξ
  rw [ContinuousMap.pow_apply,ContinuousMap.pow_apply]
  exact pow_le_pow_of_le_one (p.pos ξ).le (p.le ξ) hik

/-- Chebyshev's covariance inequality for powers, by taking the mean twice. -/
theorem M_mul (i k : ℕ) : M m a i * M m a k ≤ M m a (i+k) := by
  have h (ξ : Ω) :
      a ξ ^ i * M m a k + a ξ ^ k * M m a i ≤ a ξ ^ (i+k) + M m a (i+k) := by
    have ht : m.avg ((a ξ ^ i) • a^k + (a ξ ^ k) • a^i) ≤
        m.avg (ContinuousMap.const Ω (a ξ ^ (i+k)) + a^(i+k)) := by
      apply m.mono
      intro η
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
        ContinuousMap.pow_apply,ContinuousMap.mul_apply,smul_eq_mul,pow_add]
      rcases le_total (a ξ) (a η) with he | he
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (p.pos ξ).le he i))
          (sub_nonneg.mpr (pow_le_pow_left₀ (p.pos ξ).le he k))]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (p.pos η).le he i))
          (sub_nonneg.mpr (pow_le_pow_left₀ (p.pos η).le he k))]
    simpa only [map_add,map_smul,smul_eq_mul,m.const,M] using ht
  have ht : m.avg (M m a k • a^i + M m a i • a^k) ≤
      m.avg (a^(i+k) + ContinuousMap.const Ω (M m a (i+k))) := by
    apply m.mono
    intro ξ
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
      ContinuousMap.pow_apply,smul_eq_mul]
    simpa only [mul_comm] using h ξ
  simp only [map_add,map_smul,smul_eq_mul,m.const,M] at ht
  unfold M
  nlinarith only [ht]

theorem abs_Y (w : C(Ω,ℝ)) (n : ℕ) : |Y m a w n| ≤ ‖w‖ * M m a n := by
  have ht (ξ : Ω) : |(w*a^n) ξ| ≤ (‖w‖ • a^n) ξ := by
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
      abs_mul,abs_of_pos (pow_pos (p.pos ξ) _),smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm ξ) (pow_pos (p.pos ξ) _).le
  have he : |m.avg (w*a^n)| ≤ m.avg (‖w‖ • a^n) := by
    rw [abs_le,neg_le]
    exact ⟨by rw [← map_neg]; apply m.mono; intro ξ; exact (neg_le_abs _).trans (ht ξ),
      m.mono fun ξ => (le_abs_self _).trans (ht ξ)⟩
  simpa only [Y,M,map_smul,smul_eq_mul] using he

theorem bounds (hw : ∀ ξ ∈ m.support, 0 < w ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * M m a n ≤ Y m a w n ∧ Y m a w n ≤ ‖w‖ * M m a n := by
  obtain ⟨ξ,hξ,he⟩ := m.compact.exists_isMinOn m.nonempty w.continuous.continuousOn
  refine ⟨w ξ,hw ξ hξ, fun n => ⟨?_,(le_abs_self _).trans (p.abs_Y w n)⟩⟩
  have ht : m.avg (w ξ • a^n) ≤ m.avg (w*a^n) := by
    apply m.mono_support
    intro η hη
    rw [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he hη) (pow_pos (p.pos η) _).le
  simpa only [Y,M,map_smul,smul_eq_mul] using ht

theorem Y_pos (hw : ∀ ξ ∈ m.support, 0 < w ξ) (n : ℕ) : 0 < Y m a w n := by
  obtain ⟨c,hc,he⟩ := p.bounds hw
  exact (mul_pos hc (p.M_pos n)).trans_le (he n).1

theorem j_pos (hw : ∀ ξ ∈ m.support, 0 < w ξ) (n : ℕ) : 0 < j m a w n :=
  mul_pos (by positivity) (p.Y_pos hw n)

end Peak
#print axioms Peak.M_mul
#print axioms Peak.bounds
#print axioms Peak.j_pos
end ADM.Slice.Signed
