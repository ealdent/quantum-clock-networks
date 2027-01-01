import GowdyVolumeSpanBase

/-! # Exact trace of each launch packet

The two exponents give separate access to the two components at the
launch point. The two nonzero scalars are independent of the model,
the choice of factor and the log area. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpan
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent VolumeChart
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def moment (m : ℕ) : ℂ :=
  (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) *
    (((1^(m+1) - (-1)^(m+1)) / ((m:ℝ)+1) : ℝ) : ℂ)

theorem T_packet (m : ℕ) (e : E) : T 1 0 (packet m e) = moment m • e := by
  have h : (∫ k in Icc (-1 : ℝ) 1, Weyl.phase (-0*k) • packet m e k) =
      ∫ k in Icc (-1 : ℝ) 1, k^m • e := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (packet_ae m e).filter_mono ae_restrict_le] with k hk he
    rw [neg_zero,zero_mul,Weyl.phase_zero,one_smul,he,if_pos hk,← Complex.ofReal_pow,
      Complex.coe_smul]
  rw [T_apply,h,integral_smul_const,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),integral_pow,
    moment,mul_smul]
  simp only [Complex.coe_smul]

theorem moment_one : moment 1 = 0 := by norm_num [moment]

def first : ℂ := (Real.sqrt α : ℂ) * moment 2

def second : ℂ := moment 0

theorem first_ne : first ≠ 0 := by
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr α_pos).ne')
  unfold moment
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  norm_num

theorem second_ne : second ≠ 0 := by
  unfold second moment
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  norm_num

variable {A : Model E}

theorem f_true (A : Model E) (b : ℝ) (e : E) :
    f A 1 b (X true e) b 0 = first • e := by
  rw [f,(history A).self,X,T_packet,smul_smul]
  rfl

theorem g_true (G : Factor A F) (b : ℝ) (e : E) :
    g G 1 b (Z true e) b 0 = 0 := by
  rw [g,(history A).self,Z,T_packet,show true.toNat = 1 from rfl,
    moment_one,zero_smul,map_zero]

theorem f_false (A : Model E) (b : ℝ) (e : E) :
    f A 1 b (X false e) b 0 = 0 := by
  rw [f,(history A).self,X,T_packet,show false.toNat + 1 = 1 from rfl,
    moment_one,zero_smul,smul_zero]

theorem g_false (G : Factor A F) (b : ℝ) (e : E) :
    g G 1 b (Z false e) b 0 = second • G.B b e := by
  rw [g,(history A).self,Z,T_packet,map_smul]
  rfl

#print axioms moment
#print axioms T_packet
#print axioms moment_one
#print axioms first
#print axioms second
#print axioms first_ne
#print axioms second_ne
#print axioms f_true
#print axioms g_true
#print axioms f_false
#print axioms g_false

end ADM.Gowdy.VolumeSpan
