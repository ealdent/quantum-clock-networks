import TorusMotionBase

/-! # Flat complement, transverse projection and the mean-free position wave

The flat gauge is tested against the original tensor. Completing squares in
the lapse and shift gives a divergence coefficient of two in the squared
estimate. The free part is then restored by orthogonality. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace
open LatticeChart (Complement)
open LatticeAtlas (Free)
open LatticeLift (flux_smeared flux_flat pair_rate rate_pair)
open TorusAtlas.Complementary (flat_surjective scalar_sq)
open TorusInterpolation (flat_strong vector_poincare)
open TorusLapse (flatGauge)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {A B B' V : Tensor R} {r r' : ℝ}

private theorem dot_square (Y : Vec R) : 0 ≤ avg (dot Y Y) := by
  rw [dot,map_sum]
  exact Finset.sum_nonneg fun j _ => by rw [← sq]; exact LatticeGauge.square _

private theorem gauge_test (h : Sym A) (f : R) (Y : Vec R) :
    avg (pair A (flatGauge f Y)) =
      avg (f * pair delta A) - 2 * avg (dot Y (divT chart A)) := by
  rw [flatGauge,pair_add,pair_mul,pair_comm A delta,map_add,LatticeGauge.strain,flux_smeared]
  have e : LatticeLift.flux delta A = 0 - (divT chart A + divT chart A) := by
    funext i
    rw [flux_flat h,Pi.sub_apply,Pi.zero_apply,zero_sub,Pi.add_apply]
  rw [e,dot_sub,dot_add,show dot Y 0 = 0 by simp [dot],map_sub,map_zero,map_add]
  ring

/-- The flat complement is controlled by its trace and divergence alone. -/
theorem M_complement_sq (ha : Complement A) :
    M A ^ 2 ≤ L (pair delta A) ^ 2 + 2 * W (divT chart A) ^ 2 := by
  obtain ⟨f,Y,hm,he⟩ := flat_surjective ha
  have ht := gauge_test ha.sym f Y
  have hg := flat_strong f Y hm
  rw [← he] at ht hg
  have hs := scalar_sq 1 f (pair delta A)
  simp only [sq,one_mul,mul_one] at hs
  have hv := dot_square (Y + divT chart A)
  rw [dot_add,dot_comm (Y + _) Y,dot_comm (Y + _) (divT chart A),
    dot_add,dot_add,dot_comm (divT chart A) Y,map_add,map_add,map_add] at hv
  have htr : 0 ≤ avg (pair delta A * pair delta A) := by
    rw [← sq]
    exact LatticeGauge.square _
  rw [M,L,W,Real.sq_sqrt (LatticeGauge.normSq A),Real.sq_sqrt htr,
    Real.sq_sqrt (dot_square _)]
  linarith only [ht,hg,hs,hv,vector_poincare Y hm]

theorem M_complement (ha : Complement A) :
    M A ≤ 2 * (L (pair delta A) + W (divT chart A)) := by
  have hl : 0 ≤ L (pair delta A) := Real.sqrt_nonneg _
  have hw : 0 ≤ W (divT chart A) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [M_complement_sq ha,sq_nonneg (L (pair delta A)),
    sq_nonneg (W (divT chart A)),mul_nonneg hl hw]

/-- Orthogonal splitting with an arbitrary real coefficient, including zero. -/
theorem M_shifted_sq (hb : Complement (B - r • V)) (hv : Free V) :
    M B ^ 2 = M (B - r • V) ^ 2 + (|r| * M V) ^ 2 := by
  simp only [M,mul_pow,sq_abs,Real.sq_sqrt (LatticeGauge.normSq _)]
  rw [Osgood.Static.split B _ hb (hv.scale r),rate_pair,pair_rate,
    smul_smul,map_smul,smul_eq_mul,sq]

theorem M_projection (hb : Complement (B - r • V)) (hv : Free V) :
    |r| * M V ≤ M B := by
  apply le_of_sq_le_sq _ (show 0 ≤ M B from Real.sqrt_nonneg _)
  rw [M_shifted_sq hb hv]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem M_shifted (hb : Complement (B - r • V)) (hv : Free V) :
    M B ≤ 2 * (L (pair delta B) + W (divT chart B) + |r| * M V) := by
  have hd : divT chart (B - r • V) = divT chart B := by
    funext j
    simp only [divT,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
    change divT chart B j - divT chart (r • V) j = divT chart B j
    rw [(hv.scale r).div,Pi.zero_apply,sub_zero]
  have hc := M_complement hb
  rw [pair_sub,(hv.scale r).trace,sub_zero,hd] at hc
  have hr : 0 ≤ |r| * M V := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  calc
    M B ≤ M (B - r • V) + |r| * M V := by
      have hm : 0 ≤ M (B - r • V) := Real.sqrt_nonneg _
      apply le_of_sq_le_sq _ (add_nonneg hm hr)
      rw [M_shifted_sq hb hv,add_sq]
      linarith only [mul_nonneg hm hr]
    _ ≤ _ := by linarith only [hc,hr]

/-- Only the free coefficient can change when the free tensor is held fixed. -/
theorem M_shifted_sub (hb' : Complement (B' - r' • V)) (hb : Complement (B - r • V))
    (hv : Free V) :
    M (B' - B) ≤ 2 * (L (pair delta (B' - B)) + W (divT chart (B' - B)) +
      |r' - r| * M V) := by
  apply M_shifted _ hv
  rw [sub_smul r' r V,show B' - B - (r' • V - r • V) =
    (B' - r' • V) + -(B - r • V) by abel]
  exact hb'.add hb.neg

/-- Row-wise Poincaré, summed over all entries of the tensor. -/
theorem M_le_G_of_avg (ha : ∀ i j, avg (A i j) = 0) : M A ≤ G A := by
  apply Real.sqrt_le_sqrt
  rw [TorusStaticCurv.energy_eq]
  simp only [pair,map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [dot,TorusLapse.JX,jac,pair,map_sum,sq] using vector_poincare (A i) (ha i)

theorem M_waveQ_le_G (d : TorusAtlas.State) : M (waveQ d) ≤ G (waveQ d) := by
  apply M_le_G_of_avg
  intro i j
  simp only [waveQ,high,TorusAtlas.frame_apply,TorusModuli.uniform_zero,zero_add]
  have e := TorusAtlas.Project.expansion_pair (LatticeAtlas.synthesis d.2.1.2)
    (TorusAtlas.Complementary.source 1 i j)
  rw [TorusInterpolation.pair_source,mul_one] at e
  refine e.unique (hasSum_zero.congr_fun ?_)
  rintro ⟨p,l,t⟩
  rw [TorusAtlas.Complementary.source_read,one_mul,
    LatticeLift.mean_sine (TensorForm.forward_ne p.property),mul_zero,mul_zero]

#print axioms M_complement_sq
#print axioms M_complement
#print axioms M_shifted_sq
#print axioms M_projection
#print axioms M_shifted
#print axioms M_shifted_sub
#print axioms M_le_G_of_avg
#print axioms M_waveQ_le_G

end ADM.Quantum.Motion
