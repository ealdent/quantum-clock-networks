import Frontiers.path_capacity.extensions.PurifiedTest

/-! Fidelity controls the variation of a binary readout over every Bures-angle bounded path, even when its generator changes. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead
open scoped RealInnerProductSpace
variable {F G P N : CMat (Fin d)}

theorem fidelity (p : P.PosSemidef) (n : N.PosSemidef) (u : P.trace = 1) (v : N.trace = 1)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    |value F P - value F N| ≤ sin (turn P N) := by
  obtain ⟨Y,h,k⟩ := aligned (A := P) n
  have t : (CFC.sqrt P * (CFC.sqrt P)ᴴ).trace = 1 := by rw [PathMoments.square p,u]
  have r : (Y*Yᴴ).trace = 1 := h ▸ v
  have w := binary f g e t r
  rw [PathMoments.square p,h] at w
  have q := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow,mul_pow,norm_sub_sq_real,norm_add_sq_real,ket_unit _ t,ket_unit _ r,
    lift_trace,k] at q
  have a := sin_sq_add_cos_sq (turn P N)
  rw [turn,cos_arccos (by linarith [root_ge P N]) (root_le p n u v)] at a
  apply le_of_sq_le_sq _ (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  linarith only [q,a]

variable [NeZero d] (R : Source Interval d) {L : ℝ}

theorem diameter (lo : 0 ≤ L) (b : R.budget L) (x y : Interval) :
    turn (R.state x) (R.state y) ≤ L := by
  wlog h : x ≤ y generalizing x y
  · rw [turn,root_symm]
    exact this y x (le_of_not_ge h)
  rcases h.eq_or_lt with t|t
  · rw [t,turn_self (R.ps _) (R.tr _)];exact lo
  have s : StrictMono ![x,y] := Fin.strictMono_iff_lt_succ.mpr (by intro i;fin_cases i;exact t)
  have u := b 1 ![x,y] s
  rw [PathCode.cost,Fin.sum_univ_one] at u
  exact u

theorem pointwise (lo : 0 ≤ L) (hi : L ≤ π/2) (b : R.budget L)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) (x y : Interval) :
    value F (R.state x) ≤ value F (R.state y) + sin L := by
  have z := (le_abs_self _).trans (fidelity (R.ps x) (R.ps y) (R.tr x) (R.tr y) f g e)
  have t := z.trans (sin_le_sin_of_le_of_le_pi_div_two
    ((by linarith [pi_pos] : -(π/2) ≤ 0).trans (arccos_nonneg _)) hi (diameter R lo b x y))
  linarith only [t]

end
end DateBit
