import TorusHelixClock

/-! # Distinct intrinsic readings and nonzero Fourier amplitudes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

variable {p ε t : ℝ} {Y : ℝ → Params}

private theorem mono_sq {f : ℝ → ℝ} (hp : 0 < ε)
    (hm : StrictMonoOn f (Ioo (-ε) ε)) (hz : f 0 = 0) :
    StrictMonoOn (fun t => f t ^ 2) (Ico 0 ε) := by
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hp,hp⟩
  have sub : Ico 0 ε ⊆ Ioo (-ε) ε :=
    fun _ h => ⟨(neg_lt_zero.mpr hp).trans_le h.1,h.2⟩
  intro a ha b hb hab
  have ht : 0 ≤ f a := hz ▸ hm.monotoneOn h₀ (sub ha) ha.1
  exact pow_lt_pow_left₀ (hm (sub ha) (sub hb) hab) ht (by decide)

namespace Clock
variable (h : Clock u p ε Y)
include h

theorem zero : amplitude (Y 0) = 0 := by rw [h.initial,amplitude_kick]

theorem positive (ht : t ∈ Ioo 0 ε) : 0 < amplitude (Y t) := by
  have hy : t ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr h.pos).trans ht.1,ht.2⟩
  exact h.zero ▸ h.amp h.start hy ht.1

/-- Minus the intrinsic scalar curvature at any point, including a point
chosen differently on each slice, is strictly increasing. -/
theorem intrinsic (x : ℝ → Point) :
    StrictMonoOn (fun t => -eval (x t) (g (u.z (lift (Y t)))).ric) (Ico 0 ε) := by
  have hz : (signed ∘ Y) 0 = 0 := by simp only [Function.comp_apply,signed,h.zero,zero_mul]
  apply (mono_sq h.pos h.root hz).congr
  intro t ht
  exact (curvature_exact (h.prepared t ⟨(neg_lt_zero.mpr h.pos).trans_le ht.1,ht.2⟩).ball (x t)).symm

theorem strain :
    StrictMonoOn (fun t => contrast (u.q (lift (Y t)))) (Ico 0 ε) := by
  apply (mono_sq h.pos h.amp h.zero).congr
  intro t ht
  exact (contrast_eq (h.prepared t ⟨(neg_lt_zero.mpr h.pos).trans_le ht.1,ht.2⟩).ball).symm

theorem no_alias {a b : ℝ} (ha : a ∈ Ico 0 ε) (hb : b ∈ Ico 0 ε)
    {r : ℝ} (hr : r ≠ 0) (v : Point)
    (he : u.q (lift (Y a)) = r • LatticeChart.shifted v (u.q (lift (Y b)))) : a = b := by
  apply h.strain.injOn ha hb
  change contrast (u.q (lift (Y a))) = contrast (u.q (lift (Y b)))
  rw [he,contrast_scale _ hr,contrast_shift]

theorem forward (ht : t ∈ Ioo 0 ε) : Prepared u (Y t) :=
  h.prepared t ⟨(neg_lt_zero.mpr h.pos).trans ht.1,ht.2⟩

theorem nonconstant (ht : t ∈ Ioo 0 ε) :
    eval 0 (u.q (lift (Y t)) 1 1) ≠ eval (Real.pi • axis 0) (u.q (lift (Y t)) 1 1) :=
  varying (h.forward ht).ball (h.positive ht).ne'

theorem component_pos (ht : t ∈ Ioo 0 ε) :
    0 < component (u.q (lift (Y t))) := by
  rw [component_eq (h.forward ht).ball]
  exact mul_pos (Real.exp_pos _) (h.positive ht)

theorem negative (ht : t ∈ Ioo 0 ε) (x : Point) :
    eval x (g (u.z (lift (Y t)))).ric < 0 :=
  curved (h.forward ht).ball (h.positive ht).ne' x

theorem wave (ht : t ∈ Ioo 0 ε) :
    ∃ i : TensorForm.Index, LatticeAtlas.coefficient (lift (Y t)).2.1.2 i ≠ 0 := by
  by_contra! he
  let d := lift (Y t)
  have hv : d.2.1.2 = 0 := by
    ext i
    exact (mul_eq_zero.mp (he i)).resolve_left (LatticeAtlas.envelope_pos i).ne'
  have hs : u.q d = Real.exp (2*d.1) • (delta + TorusModuli.uniform d.2.1.1) := by
    rw [u.decoded_metric (h.forward ht).ball,frame_apply,hv,map_zero,add_zero]
  apply h.nonconstant ht
  change eval 0 (u.q d 1 1) = eval (Real.pi • axis 0) (u.q d 1 1)
  rw [hs]
  simp [TorusModuli.uniform,delta]

end Clock

#print axioms Clock.intrinsic
#print axioms Clock.no_alias
#print axioms Clock.wave

end ADM.Quantum.TorusAtlas.Helix
