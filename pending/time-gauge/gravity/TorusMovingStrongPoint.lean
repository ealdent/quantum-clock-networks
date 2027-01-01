import TorusMovingStrongBase

/-! # Pointwise strong bounds for two solutions on one scale slice

The flat splitting estimates the full momentum from the two free data.
The converse bound uses a corrected representative at arbitrary tolerance
and is valid even when the relative energy vanishes.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c C K : ℝ} {u : Atlas s c} {d z d' z' : Input}

namespace Strong

variable {E : ℝ}

/-- The free momentum includes the constant shear modes. -/
theorem point (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1)
    (hK : 0 < K) (hσ : exp (-(2*z.1)) ≤ E)
    (hq : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000))
    (ha : ∀ x, Cap x (scalarA u d z) (1/144))
    (hD : L (scalarD u d z) ≤ K * H2 (displacement d z))
    (hw : W (divT chart (momentum u d z)) ≤
      1/8 * (H1 (displacement d z) + M (momentum u d z))) :
    M (momentum u d z) + W (divT chart (momentum u d z)) ≤
      6 * (K + 1 + E) * strength d z := by
  have hf : LatticeAtlas.Free (free d z) := TorusAtlas.frame_free _
  have hb := M_shifted (complement hd hz hr) hf
  rw [abs_of_pos (Real.exp_pos _)] at hb
  have hE := (Real.exp_pos _).le.trans hσ
  have hx := displacement_le d z
  have ht := hD.trans (mul_le_mul_of_nonneg_left hx hK.le)
  have hp := mul_le_mul hσ (free_le d z) (M_nonneg _) hE
  have hv : W (divT chart (momentum u d z)) ≤ M (momentum u d z)/8 + strength d z := by
    linarith only [hw,(h1_le _).trans hx,strength_nn d z]
  exact (shifted (mul_nonneg (Real.exp_pos _).le (M_nonneg _)) hb hq ha
    (scalar_split hd hz hr) hv).trans (by linarith only [ht,hp])

/-- Send the gauge tolerance to zero after recovering the full momentum.
The scalar term is estimated at the actual reference metric. -/
theorem recover_full (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1)
    (hK : 0 < K) (hC : 1 ≤ C)
    (hq : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000))
    (ha : ∀ x, Cap x (scalarA u d z) (1/144))
    (hD : L (scalarD u d z) ≤ K * H2 (displacement d z)) (hc : Control u d z C) :
    M (momentum u d z) ≤ 50*C*sqrt (energy u d z) + 3*K*H2 (displacement d z) := by
  have hC₀ := zero_lt_one.trans_le hC
  have ht : L (pair (g (u.core z)).q (momentum u d z)) ≤
      M (momentum u d z) / 8 + K*H2 (displacement d z) := by
    rw [scalar_split hd hz hr]
    refine (L_add _ _).trans (add_le_add ?_ hD)
    exact (gauge_pair_cap (m:=1/72) (fun x => (ha x).le (by norm_num)) _).trans_eq (by ring)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f,_,_,hf⟩ := hc.gauge (ε / (50*C)) (by positivity)
  have he := mul_div_cancel₀ ε (by positivity : (50:ℝ)*C ≠ 0)
  linarith only [Moving.recover hq (momentum u d z) f,ht,hf,he,hε,
    W_nonneg (grad chart f),mul_nonneg hC₀.le (Real.sqrt_nonneg (energy u d z)),
    mul_nonneg hK.le (H2_nonnegative (displacement d z))]

/-- Orthogonal projection and the reciprocal scale recover the free part. -/
theorem free_point (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1)
    (hK : 0 < K) (hC : 1 ≤ C) (hτ : exp (2*z.1) ≤ E)
    (hq : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000))
    (ha : ∀ x, Cap x (scalarA u d z) (1/144))
    (hD : L (scalarD u d z) ≤ K * H2 (displacement d z)) (hc : Control u d z C) :
    M (free d z) ≤ E * (50*C + 3*K) * (sqrt (energy u d z) + H2 (displacement d z)) := by
  have hf : LatticeAtlas.Free (free d z) := TorusAtlas.frame_free _
  have hp := M_projection (complement hd hz hr) hf
  rw [abs_of_pos (Real.exp_pos _)] at hp
  have hb := recover_full hd hz hr hK hC hq ha hD hc
  calc
    M (free d z) = exp (2*z.1) * (exp (-(2*z.1)) * M (free d z)) := by
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _ ≤ E * M (momentum u d z) :=
      mul_le_mul hτ hp (mul_nonneg (Real.exp_pos _).le (M_nonneg _))
        ((Real.exp_pos _).le.trans hτ)
    _ ≤ _ := by
      rw [mul_assoc E]
      apply mul_le_mul_of_nonneg_left _ ((Real.exp_pos _).le.trans hτ)
      linarith only [hb,mul_nonneg (zero_le_one.trans hC) (H2_nonnegative (displacement d z)),
        mul_nonneg hK.le (Real.sqrt_nonneg (energy u d z))]

#print axioms point
#print axioms recover_full
#print axioms free_point

end Strong
end ADM.Quantum.Motion.Moving
