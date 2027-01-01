import TorusMovingStrongPoint

/-! # Moving both endpoints at fixed free displacement and free momentum

The scales agree inside each pair. Between the pairs the scale may move,
so the free tensor contributes its change of coefficient.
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

variable {E S Q₀ : ℝ}

/-- The coefficient changes and the inhomogeneous divergence are charged
to the first pair. The second pair supplies the small trace multiplier. -/
theorem difference (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1)
    (hd' : Ball s u.t d') (hz' : Ball s u.t z') (hr' : d'.1 = z'.1)
    (hX : displacement d z = displacement d' z') (hV : free d z = free d' z')
    (hS : 0 < S) (hQ : 0 < Q₀) (hC : 0 < C) (hE : 1 ≤ E)
    (hσ : |exp (-(2*z'.1)) - exp (-(2*z.1))| ≤ E * ‖z'-z‖)
    (hq : ∀ x, Cap x ((g (u.core z')).q - delta) (1/256000))
    (ha : ∀ x, Cap x (scalarA u d' z') (1/144))
    (hl : ∀ x, Cap x ((g (u.core z')).q - (g (u.core z)).q) (Q₀ * ‖z'-z‖))
    (hs : ScalarSecant u d' z' d z S)
    (hb : M (momentum u d z) ≤ K * strength d z)
    (hw : W (divT chart (momentum u d' z' - momentum u d z)) ≤
      1/8 * M (momentum u d' z' - momentum u d z) +
        C * (‖d'-d‖+‖z'-z‖) * (H1 (displacement d z) + M (momentum u d z))) :
    M (momentum u d' z' - momentum u d z) +
      W (divT chart (momentum u d' z' - momentum u d z)) ≤
      6 * (S + 9*(S+Q₀)*K + C*(1+K) + E) * (‖d'-d‖+‖z'-z‖) * strength d z := by
  let t := ‖d'-d‖ + ‖z'-z‖
  have ht : 0 ≤ t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hzle : ‖z'-z‖ ≤ t := le_add_of_nonneg_left (norm_nonneg _)
  have hE₀ := zero_le_one.trans hE
  have hf : LatticeAtlas.Free (free d z) := TorusAtlas.frame_free _
  have hm := complement hd' hz' hr'
  rw [← hV] at hm
  have hM := M_shifted_sub hm (complement hd hz hr) hf
  have he := trace_sub (scalar_split hd' hz' hr') (scalar_split hd hz hr)
  rw [one_div,inv_mul_eq_div] at hw
  have h := shifted (mul_nonneg (abs_nonneg _) (M_nonneg _)) hM hq ha he hw
  have hcoeff : ∀ x, Cap x ((scalarA u d' z' - scalarA u d z) -
      ((g (u.core z')).q - (g (u.core z)).q)) ((S+Q₀)*t) := by
    intro x
    rw [add_mul]
    exact ((hs.A x).minus (hl x)).le
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzle hQ.le))
  have hx := displacement_le d z
  have hD := (hs.strong hX.symm).trans
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hS.le ht))
  have hA := (gauge_pair_cap hcoeff (momentum u d z)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have hL := (L_add _ _).trans (add_le_add hD hA)
  have hW := mul_le_mul_of_nonneg_left (add_le_add ((h1_le _).trans hx) hb)
    (mul_nonneg hC.le ht)
  have hV' := mul_le_mul (hσ.trans (mul_le_mul_of_nonneg_left hzle hE₀))
    (free_le d z) (M_nonneg _) (mul_nonneg hE₀ ht)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hL hW) hV')
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_)
  unfold t
  ring

#print axioms difference

end Strong
end ADM.Quantum.Motion.Moving
