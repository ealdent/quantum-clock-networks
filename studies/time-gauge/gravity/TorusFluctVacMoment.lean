import TorusOrbitEnergy

/-! # Vacuum label moments and the summable lattice weight -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open MeasureTheory
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots rawQ rawP data bound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open scoped ComplexConjugate

/-- One occupied mode in the identity matrix gives the second moment of
the corresponding coordinate under the unweighted vacuum law. -/
theorem label_second (i : AllMode) :
    Integrable (fun z : Labels => ‖z i‖ ^ 2) (law AllMode) ∧
      (∫ z : Labels, ‖z i‖ ^ 2 ∂law AllMode) = 1 := by
  have h := matrix_one (i ::ₘ 0) (i ::ₘ 0)
  have hc (z : Labels) : coeff (i ::ₘ 0) z = z i := by
    rw [coeff,Bargmann.mono_cons,Bargmann.mono_zero]
    simp [factorials]
  simp only [matrix,hc,Complex.ofReal_one,mul_one,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,integral_complex_ofReal,if_true] at h
  have he := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  refine ⟨?_,he⟩
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans he)

/-- The two circular labels need no independence argument. -/
theorem pair_second {f : Labels → ℝ} (hf : Integrable (fun z => f z ^ 2) (law AllMode))
    (l r : AllMode) (t : ℝ) (hb : ∀ z, |f z| ≤ |t| * (‖z l‖ + ‖z r‖)) :
    (∫ z, f z ^ 2 ∂law AllMode) ≤ 4 * t ^ 2 := by
  obtain ⟨hl,el⟩ := label_second l
  obtain ⟨hr,er⟩ := label_second r
  calc
    _ ≤ ∫ z : Labels, (2 * t ^ 2) * (‖z l‖ ^ 2 + ‖z r‖ ^ 2) ∂law AllMode := by
      refine integral_mono hf ((hl.add hr).const_mul _) fun z => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
      rw [sq_abs,mul_pow,sq_abs] at he
      refine he.trans ?_
      rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z l‖ - ‖z r‖)]) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul,integral_add hl hr,el,er]; ring

/-- Lattice weight left after interpolation, including two derivatives and at most linear growth of the widths. -/
def waveWeight (i : Index) := K i ^ 4 * envelope i ^ ((1:ℝ)/5)

theorem waveWeight_nonneg (i : Index) : 0 ≤ waveWeight i :=
  mul_nonneg (pow_nonneg (K_pos _).le _) (Real.rpow_nonneg (envelope_pos _).le _)

theorem waveWeight_sum : Summable waveWeight := by
  refine Summable.of_nonneg_of_le waveWeight_nonneg ?_
    (LatticeAtlas.reciprocal_sum.mul_left ((Nat.factorial 8 : ℝ) / ((1:ℝ)/5) ^ 8))
  intro i
  have hk := K_pos i
  have ht : 0 ≤ LatticeAtlas.length i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : envelope i ^ ((1:ℝ)/5) ≤ Real.exp (-((1/5) * K i)) := by
    rw [envelope,← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [LatticeAtlas.loss,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),waveWeight]
  calc
    _ = K i ^ 8 * envelope i ^ ((1:ℝ)/5) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K i ^ 8)).trans
      (exponential_cost (by norm_num : (0:ℝ) < 1/5) 8 hk)

def clipScale (a : ℝ) := (4:ℝ) ^ ((9:ℝ)/10) * a ^ ((1:ℝ)/5)

theorem clipScale_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ clipScale a := by
  unfold clipScale
  positivity

/-- Interpolate the *expectations* using the raw second moment and the
deterministic squared clipping radius. This also works when the mean is zero. -/
theorem interpolate_second {x m a : ℝ} (i : Index) (hm : 0 < m) (ha : 0 < a)
    (hx : 0 ≤ x) (hraw : x ≤ 4 * m ^ 2) (hcap : x ≤ (envelope i * a) ^ 2) :
    x ≤ envelope i ^ ((1:ℝ)/5) * clipScale a * m ^ ((9:ℝ)/5) := by
  have he := envelope_pos i
  calc
    x = x ^ ((9:ℝ)/10) * x ^ ((1:ℝ)/10) := by
      rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
      norm_num
    _ ≤ (4 * m ^ 2) ^ ((9:ℝ)/10) * ((envelope i * a) ^ 2) ^ ((1:ℝ)/10) :=
      mul_le_mul (Real.rpow_le_rpow hx hraw (by norm_num))
        (Real.rpow_le_rpow hx hcap (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg _),
        ← Real.rpow_natCast_mul hm.le,← Real.rpow_natCast_mul (mul_nonneg he.le ha.le),
        Real.mul_rpow he.le ha.le,clipScale]
      norm_num
      ring

#print axioms label_second
#print axioms pair_second
#print axioms waveWeight_sum
#print axioms interpolate_second
end ADM.Quantum.Osgood.Noise
