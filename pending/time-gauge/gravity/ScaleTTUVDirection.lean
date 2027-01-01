import ScaleTTWave
import ScaleTTTriple

/-! # A cutoff-independent norm estimate for a six-site displacement -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freq pol TT)
open EinsteinVertex (A₁ A₂ A₃ norm₁ norm₂ norm₃ tt₁ tt₂ tt₃)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


variable {n : ℕ} {S : Finset Site} (b : Frame)

theorem Frame.metricDirection_add (x y : Coord S) (i : Mode S) :
    b.metricDirection (x + y) i = b.metricDirection x i + b.metricDirection y i := by
  apply Complex.ext <;> simp [Frame.metricDirection,mul_add]
  split <;> ring

theorem Frame.metric_norm_add (x y : Coord S) :
    ∑ i, ‖b.metricDirection (x + y) i‖ ≤
      (∑ i, ‖b.metricDirection x i‖) + ∑ i, ‖b.metricDirection y i‖ := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Frame.metricDirection_add]; exact norm_add_le _ _

theorem Frame.metric_norm_unit (a : ℝ) (i : ↥S) :
    ∑ j, ‖b.metricDirection (a • unitCoord i 1) j‖ = |a| * b.width i.val / b.unit := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · have hu := b.positive
    have hw := b.pos i.val
    have hm (c : ℝ) : ‖(⟨0,c⟩ : ℂ)‖ = |c| := by
      have h : (⟨0,c⟩ : ℂ) = c * Complex.I := by apply Complex.ext <;> simp
      simp [h]
    simp [metricDirection,unitCoord,hm,abs_mul,abs_div,
      abs_of_pos hw,abs_of_pos hu]
    ring
  · intro j _ hji
    simp [metricDirection,unitCoord,hji,show (⟨0,0⟩ : ℂ) = 0 from rfl]
  · simp

theorem pol_abs_sum {p : LatticeTT.Lattice} {A : Tensor ℝ}
    (hp : p ≠ 0) (ha : TT p A) (hn : pair A A = 2) :
    |pair (pol p 0) A / 2| + |pair (pol p 1) A / 2| ≤ Real.sqrt 2 := by
  have h := LatticeTT.pol_parseval hp ha A
  rw [hn,Fin.sum_univ_two] at h
  apply (Real.le_sqrt (by positivity) (by norm_num)).mpr
  have hv : |pair (pol p 0) A / 2|^2 + |pair (pol p 1) A / 2|^2 = 1 := by
    rw [sq_abs,sq_abs]
    linarith
  nlinarith only [hv,sq_nonneg (|pair (pol p 0) A / 2| - |pair (pol p 1) A / 2|)]

theorem Frame.metric_norm_ray (p : TensorForm.Ray) (hp : ∀ j : Fin 2, (p,j) ∈ S)
    {A : Tensor ℝ} (ht : TT p.val A) (hA : pair A A = 2)
    {W : ℝ} (hb : ∀ j : Fin 2, b.width (p,j) ≤ W) :
    ∑ i, ‖b.metricDirection (rayCosine p hp A) i‖ ≤ Real.sqrt 2 * W / b.unit := by
  have hu := b.positive
  have hW := (b.pos _).trans_le (hb 0)
  rw [rayCosine]
  apply (b.metric_norm_add _ _).trans
  rw [b.metric_norm_unit,b.metric_norm_unit,← add_div]
  apply div_le_div_of_nonneg_right _ hu.le
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hb 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb 1) (abs_nonneg _))) ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (pol_abs_sum (TensorForm.forward_ne p.property) ht hA) hW.le

variable (hn : 0 < n) (hS : waveSites n hn ⊆ S)

theorem Frame.metric_wave_supported (i : Mode S)
    (hi : b.metricDirection (waveCoord hn hS 1 1 1) i ≠ 0) :
    i.1.val ∈ waveSites n hn := by
  by_contra nh
  have hu (k : ↥S) (hk : k.val ∈ waveSites n hn) (j : Fin 2) : unitCoord k 1 i.1 j = 0 := by
    have ne : i.1 ≠ k := fun e => nh (e.symm ▸ hk)
    simp [unitCoord,ne]
  have hx (j : Fin 2) : waveCoord hn hS 1 1 1 i.1 j = 0 := by
    simp (disch := simp [mem_waveSites hn,waveRay₁,waveRay₂,waveRay₃]) only
      [waveCoord,rayCosine,Pi.add_apply,Pi.smul_apply,hu,smul_zero,add_zero]
  apply hi
  apply Complex.ext <;> simp [metricDirection,hx]

theorem Frame.metric_norm_wave {W : ℝ} (hb : ∀ i ∈ waveSites n hn, b.width i ≤ W) :
    ∑ i, ‖b.metricDirection (waveCoord hn hS 1 1 1) i‖ ≤ 3 * Real.sqrt 2 * W / b.unit := by
  have h₁ := b.metric_norm_ray (waveRay₁ n hn) (wave_mem₁ hn hS) (tt₁ n) norm₁
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inl rfl)))
  have h₂ := b.metric_norm_ray (waveRay₂ n hn) (wave_mem₂ hn hS) (tt₂ n) norm₂
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inr (.inl rfl))))
  have h₃ := b.metric_norm_ray (waveRay₃ n hn) (wave_mem₃ hn hS) (tt₃ n).reverse norm₃
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inr (.inr rfl))))
  simp only [waveCoord,one_smul]
  apply (b.metric_norm_add _ _).trans
  refine (add_le_add ((b.metric_norm_add _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_
  ring

#print axioms Frame.metric_norm_wave
#print axioms Frame.metric_wave_supported
end ADM.Quantum.ScaleTT
