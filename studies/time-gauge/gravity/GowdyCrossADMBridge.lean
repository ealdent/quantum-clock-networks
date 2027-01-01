import GowdyCrossADMPull

/-! # The ADM kinetic map inverts the computed trace reversal

The check uses the existing kinetic map, including its factor of two.
It is pointwise and uses the three-dimensional metric only.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real
set_option maxHeartbeats 980000
set_option maxRecDepth 3000

variable {L : ℝ} {p : ℝ × ℝ}

def pointMetric (C : Chart ℝ) (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) : Metric C :=
  fromMetric C (spatial L φ ψ γ p) (volume L φ ψ γ p) (volume L φ ψ γ p)⁻¹
    (spatial_sym L φ ψ γ p) (by rw [← sq,volume,sq_sqrt (det_pos hL φ ψ γ hp).le])
    (mul_inv_cancel₀ (volume_pos hL φ ψ γ hp).ne')

theorem point_inverse (C : Chart ℝ) (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    (pointMetric C hL φ ψ γ hp).b = reciprocal L φ ψ γ p := by
  let g := pointMetric C hL φ ψ γ hp
  have h : act (reciprocal L φ ψ γ p) g.q = delta := inverse_identity hL φ ψ γ hp
  change g.b = _
  rw [← delta_act g.b,← h,act_assoc,g.reverse,act_delta]

private theorem recover {C : Chart ℝ} (g : Metric C) (k : Tensor ℝ) :
    let P := g.v • (both g.b k - pair g.b k • g.b)
    both g.q P - (half ℝ * pair g.q P) • g.q = g.v • k := by
  have h : both g.b g.q = g.b := by
    rw [both_act,sym_transpose g.sb,← act_assoc,g.inverse,delta_act]
  dsimp only
  rw [both_mul,both_sub,both_cancel _ _ g.reverse,both_mul,g.lower_inverse,
    pair_mul,pair_sub,pair_mul,pair_both _ _ _ g.sb,h,g.trace_dim,pair_comm k g.b]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,show half ℝ = 1/2 from rfl]
  ring

theorem kineticMap_eq (C : Chart ℝ) (ε : ℝ) (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    (2:ℝ) • ((pointMetric C hL φ ψ γ hp).kineticMap (lapse L φ ψ γ p)
      (momentum ε L φ ψ γ p) 0).1 = ε • velocity L φ ψ γ p := by
  let g := pointMetric C hL φ ψ γ hp
  let k := K ε L φ ψ γ p
  have hm : momentum ε L φ ψ γ p = g.v • (both g.b k - pair g.b k • g.b) := by
    rw [show g.b = _ from point_inverse C hL φ ψ γ hp]
    rfl
  rw [hm]
  change (2:ℝ) • ((lapse L φ ψ γ p * g.w) •
    (both g.q _ - (half ℝ * pair g.q _) • g.q)) = _
  rw [recover g k]
  change (2:ℝ) • ((lapse L φ ψ γ p * g.w) •
    (g.v • ((ε/(2*lapse L φ ψ γ p)) • velocity L φ ψ γ p))) = _
  simp only [smul_smul]
  have hn := lapse_pos hL φ ψ γ hp
  congr 1
  rw [mul_assoc (lapse L φ ψ γ p) g.w,← mul_assoc g.w, mul_comm g.w g.v, g.volume,one_mul]
  field_simp

#print axioms pointMetric
#print axioms point_inverse
#print axioms kineticMap_eq

end ADM.Gowdy.Cross.Canonical
