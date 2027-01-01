import HJNonclosable
import ADMLinearLapse

/-! # Sequential failure of closability in the pointwise topology -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem volume_sq_pos {N : R} (h : N ≠ 0) (z : Q) :
    0 < region.calculus.value z (smearedVolume (N*N)) := by
  obtain ⟨x, hx⟩ : ∃ x, eval x N ≠ 0 := by
    by_contra! e
    exact h (eval_ext (fun y => by rw [map_zero, e]))
  rw [volume_value]
  refine avg_pos_of_point _ ?_ x ?_
  · intro y
    rw [map_mul, map_mul]
    exact mul_nonneg (mul_self_nonneg _) (g_positive z y).le
  · rw [map_mul, map_mul]
    exact mul_pos (mul_self_pos.mpr hx) (g_positive z x)

theorem residue_ne_at {N : R} (h : N ≠ 0) {p : Wave} {z : Q} (hp : p.val z ≠ 0) :
    (residue N N p).val z ≠ 0 := by
  rw [residue_eval]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (volume_sq_pos h z).ne')) hp

theorem residue_ne {N : R} (h : N ≠ 0) {p : Wave} (hp : p ≠ 0) : residue N N p ≠ 0 := by
  intro e
  apply hp
  apply Subtype.ext
  funext z
  change p.val z = 0
  by_contra hz
  exact residue_ne_at h hz (by rw [e]; rfl)

/-- Every nonzero lapse admits a wave-valued defect. Even all
first-order shifts of the input sequence tend pointwise to zero. -/
theorem nonzero_lapse (u : Interaction) (Λ : ℝ) {N : R} (h : N ≠ 0) :
    ∃ (f : ℕ → Wave) (q : Wave),
      (∀ z, q.val z ≠ 0) ∧
      (∀ z, Tendsto (fun k => (f k).val z) atTop (𝓝 0)) ∧
      (∀ (s : region.calculus.Shift) z,
        Tendsto (fun k => (Calculus.D s (f k)).val z) atTop (𝓝 0)) ∧
      (∀ z, Tendsto (fun k => (H u Λ N (f k)).val z) atTop (𝓝 (q.val z))) :=
  ⟨probe N seed, residue N N seed, fun z => residue_ne_at h (by rw [seed_apply]; norm_num),
    probe_zero N seed, fun s => shift_probe s N seed, H_probe u Λ N N seed⟩

/-- Sequential closability with both input and output convergence
tested by evaluation at every smooth configuration. -/
def SeqClosable (A : Module.End ℂ Wave) : Prop :=
  ∀ (f : ℕ → Wave) (q : Wave),
    (∀ z, Tendsto (fun k => (f k).val z) atTop (𝓝 0)) →
    (∀ z, Tendsto (fun k => (A (f k)).val z) atTop (𝓝 (q.val z))) → q = 0

theorem normal_iff (u : Interaction) (Λ : ℝ) (N : R) :
    SeqClosable (H u Λ N) ↔ N = 0 := by
  constructor
  · intro hc
    by_contra hn
    obtain ⟨f,q,hq,hf,_,hH⟩ := nonzero_lapse u Λ hn
    have e := hc f q hf hH
    exact hq (flat 0) (by rw [e]; rfl)
  · rintro rfl
    rw [H_zero]
    intro f q _ h
    apply Subtype.ext
    funext z
    exact tendsto_nhds_unique (h z) tendsto_const_nhds

#print axioms volume_sq_pos
#print axioms residue_ne_at
#print axioms residue_ne
#print axioms nonzero_lapse
#print axioms normal_iff
end ADM.Quantum.HJ.Oscillation
