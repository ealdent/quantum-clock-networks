import GowdyVolumeGraphKernel
import GowdyVolumeRotorLattice

/-! # The q momentum and a single spatial edge on the finite rotor

Two applications of a unit kick change the signed q representative at
the chosen site and preserve the readout at its spatial neighbor. This
uses at least three field values and two spatial sites, with no parity
hypothesis on either modulus.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

def gap (δ hbar b : ℝ) := min ((hbar/(2*δ))^2) ((Real.exp b * δ)^2/3)

theorem gap_nonneg : 0 ≤ gap δ hbar b := by
  unfold gap
  positivity

theorem gap_pos (hδ : δ ≠ 0) (hh : hbar ≠ 0) : 0 < gap δ hbar b := by
  unfold gap
  positivity

theorem gap_mono : Monotone (gap δ hbar) := by
  intro a b hab
  unfold gap
  refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hab) 2) (sq_nonneg _)

def oneKick (i : ZMod N) : Config N m := kick i (1,0)

omit [NeZero N] [NeZero m] in
theorem kick_separates (hN : 2 ≤ N) (hm : 3 ≤ m)
    (i : ZMod N) (c : Config N m) :
    let u : Config N m := oneKick i
    (c (i+1)).1 ≠ (c i).1 ∨ ((c+u+u) (i+1)).1 ≠ ((c+u+u) i).1 := by
  have hn : (1 : ZMod N) ≠ 0 := by
    have h : ((1:ℕ) : ZMod N) ≠ 0 :=
      fun e => (not_le.mpr hN) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    simpa using h
  have ht : (2 : ZMod m) ≠ 0 := by
    have h : ((2:ℕ) : ZMod m) ≠ 0 := by
      intro e
      have he := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((ZMod.natCast_eq_zero_iff _ _).mp e)
      omega
    simpa using h
  have hi : i + 1 ≠ i := fun e => hn (add_eq_left.mp e)
  dsimp only [oneKick]
  simp only [Pi.add_apply,kick_apply,if_neg hi,if_true,add_zero,Prod.fst_add]
  by_cases h : (c (i+1)).1 = (c i).1
  · right
    rw [h,add_assoc,one_add_one_eq_two]
    exact fun e => ht (add_eq_left.mp e.symm)
  exact Or.inl h

theorem momentum_edge (i : ZMod N) (x : Space N m) (c : Config N m) :
    let u : Config N m := oneKick i
    (hbar/(2*δ))^2 * ‖x (c+u+u) - x c‖^2 =
      spacing N ^ 2 * ‖(A).p i x (c+u)‖^2 := by
  have hh := (spacing_pos N).ne'
  dsimp only [oneKick]
  rw [p_apply,add_sub_cancel_right,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,factor,
    ← div_div hbar (2*δ) (spacing N),← mul_assoc,← mul_pow (spacing N),mul_div_cancel₀ _ hh]

omit [NeZero N] [NeZero m] in
private theorem abs_readQ_diff {i j : ZMod N} (c : Config N m) (h : (c j).1 ≠ (c i).1) :
    |δ| ≤ |readQ δ j c - readQ δ i c| := by
  have hn : (c j).1.valMinAbs - (c i).1.valMinAbs ≠ 0 := by
    intro e
    have h' := congrArg (fun z : ℤ => (z : ZMod m)) (sub_eq_zero.mp e)
    exact h (by simpa only [ZMod.coe_valMinAbs] using h')
  have h₁ : (1:ℝ) ≤ |((c j).1.valMinAbs : ℝ) - ((c i).1.valMinAbs : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [readQ,readQ,← mul_sub,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h₁

theorem gradient_edge (i : ZMod N) (x : Space N m) (c : Config N m)
    (h : (c (i+1)).1 ≠ (c i).1) :
    (Real.exp b * δ)^2 * ‖x c‖^2 ≤
      spacing N ^ 2 * ‖(Real.exp b • diff (A).q i x) c‖^2 := by
  have hh := (spacing_pos N).ne'
  rw [PiLp.smul_apply,diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    PiLp.smul_apply,PiLp.sub_apply,q_apply,q_apply,← sub_mul,← Complex.ofReal_sub,
    norm_smul,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,inv_pow]
  have hb := pow_le_pow_left₀ (abs_nonneg δ) (abs_readQ_diff δ c h) 2
  rw [sq_abs] at hb
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms gap
#print axioms gap_nonneg
#print axioms gap_pos
#print axioms gap_mono
#print axioms oneKick
#print axioms kick_separates
#print axioms momentum_edge
#print axioms gradient_edge

end ADM.Gowdy.VolumeGraph
