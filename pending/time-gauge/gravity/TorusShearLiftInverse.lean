import TorusShearLiftSlice

/-! # The averaged inverse metric remains noncentral after restriction -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open TorusModuli (basis basis_pair)
open TorusAtlas (Atlas Ball)
open LatticeChart (shifted shifted_delta avg_pair_shift)
open LatticeLift (pair_rate)
namespace Slice
variable {s c : ℝ} {u : Atlas s c} {r : ℝ}

private theorem shift_inverse {z w : Q} {v : Point} (hq : shifted v (g z).q = (g w).q) :
    shifted v (g z).b = (g w).b := by
  have e : act (shifted v (g z).b) (g w).q = delta := by
    rw [← hq,← shifted_delta v,← (g z).inverse]
    funext i j
    apply eval_ext
    intro x
    simp only [act,shifted,map_sum,map_mul,eval_translate]
  calc
    _ = act (shifted v (g z).b) (act (g w).q (g w).b) := by rw [(g w).reverse,act_delta]
    _ = _ := by rw [← act_assoc,e,delta_act]

theorem preservesInv (u : Atlas s c) (r : ℝ) (B : Tensor R) (hb : ∀ v, shifted v B = B) :
    Preserves u r (mult (inverse B)) := by
  intro ψ φ h d e v hv
  have b := shift_inverse (z:=u.z d.val) (w:=u.z e.val) hv
  have g := avg_pair_shift v B (g (u.z d.val)).b
  rw [b,hb] at g
  have x : region.calculus.value (u.z e.val) (inverse B) =
      region.calculus.value (u.z d.val) (inverse B) := by
    change avg (region.read _ _) = avg (region.read _ _)
    rw [inverse_read,inverse_read,g]
  change (mult _ ψ).val _ = (mult _ φ).val _
  rw [mult_apply,mult_apply,x]
  exact congrArg (_ * ·) (h d e v hv)

def invOp (u : Atlas s c) (r : ℝ) (B : Tensor R) (hb : ∀ v, shifted v B = B) :
    Op (Space u r) := down _ (preservesInv u r B hb)

theorem inv_read (x : Space u r) (d : data u r) (hb : ∀ v, shifted v B = B) :
    (invOp u r B hb x).val d = (avg (pair B (g (u.z d.val)).b):ℂ) * x.val d := by
  obtain ⟨ψ,eq⟩ := x.property.1
  rw [invOp,down_rep _ eq,← eq]
  change (mult _ ψ).val _ = _ * ψ.val _
  rw [mult_apply]
  change (avg (region.read _ _):ℂ) * _ = _
  rw [inverse_read]

private theorem before (V : Interaction) (Λ r : ℝ) (i : Fin 5) (B : Tensor R) :
    move (shapeP (normalOp V Λ) detOp positions r i) (mult (inverse B)) =
      (Real.exp (2*r):ℂ) • mult ((shiftA (basis i)).S (inverse B)) := by
  have g : build (normalOp V Λ) detOp positions (basis i) = Calculus.D (shiftA (basis i)) :=
    actual_build _ _ (basis_sym i)
  rw [shapeP,g,smul_move,shift_read]

theorem inverse_rate (x : Space u r) (d : data u r) (hb : ∀ v, shifted v B = B)
    (i : Fin 5) (V : Interaction) (Λ : ℝ) :
    (move (momentumOp u r i V Λ) (invOp u r B hb) x).val d =
      ((-Real.exp (2*r) * avg (pair B (both (g (u.z d.val)).b (basis i)))):ℝ) * (x.val d:ℂ) := by
  obtain ⟨ψ,eq⟩ := x.property.1
  rw [momentumOp,invOp,down_move _ _ eq,before,← eq]
  change (((Real.exp (2*r):ℂ) • mult _) ψ).val _ = _ * ψ.val _
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    mult_apply,shiftA_value,inverse_vel,project_pack _ (basis_sym i),unpack_pack,map_neg]
  push_cast
  ring

def center (u : Atlas s c) : data u s :=
  ⟨(s,0,0),u.near.self_of_nhds,rfl,u.diagonal u.near.self_of_nhds⟩

private theorem centered (u : Atlas s c) (A : Tensor R) :
    both (g (u.z (center u).val)).b A = (Real.exp (2*s))⁻¹ • ((Real.exp (2*s))⁻¹ • A) := by
  let z := u.z (center u).val
  have q : (g z).q = Real.exp (2*s) • delta := by
    change u.q (center u).val = _
    rw [u.decoded_metric (center u).property.1,show (center u).val.2.1 = 0 from rfl,
      map_zero,add_zero]
    rfl
  have b : (g z).b = (Real.exp (2*s))⁻¹ • delta := by
    have e := (g z).inverse
    rw [q] at e
    have scale (B : Tensor R) (a : ℝ) : act B (a • (delta:Tensor R)) = a • B := by
      ext i j
      simp [act,delta]
    rw [scale] at e
    exact (inv_smul_smul₀ (Real.exp_pos _).ne' _).symm.trans (congrArg (_ • ·) e)
  change both (g z).b _ = _
  rw [b]
  funext i j
  simp only [both,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,mul_smul_comm]
  exact congrArg ((Real.exp (2*s))⁻¹ • ·) (congrArg ((Real.exp (2*s))⁻¹ • ·)
    (congrFun (congrFun (delta_both A) i) j))

/-- The inverse coefficient in the metric bracket is not a scalar, even on
translation-invariant functions of exact vacuum data. -/
theorem inverse_noncentral (u : Atlas s c) (i : Fin 5) (V : Interaction) (Λ : ℝ) :
    move (momentumOp u s i V Λ)
      (invOp u s (basis i) (fun v => TorusAtlas.Homogeneous.uniform_shift v _)) ≠ 0 := by
  intro h
  have e := congrFun (congrArg Subtype.val (LinearMap.congr_fun h (one u s))) (center u)
  rw [inverse_rate,centered,pair_rate,pair_rate,map_smul,map_smul,basis_pair,if_pos rfl,
    smul_eq_mul,smul_eq_mul] at e
  have h1 : (one u s).val (center u) = 1 := seed_apply _
  rw [h1,mul_one,mul_one] at e
  change ((_ : ℝ) : ℂ) = 0 at e
  exact (mul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne')
    (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne')
      (inv_ne_zero (Real.exp_pos _).ne'))) (Complex.ofReal_eq_zero.mp e)

#print axioms preservesInv
#print axioms inv_read
#print axioms inverse_rate
#print axioms inverse_noncentral
end Slice

end ADM.Quantum.ShearLift
