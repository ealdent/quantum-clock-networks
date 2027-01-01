import LatticeExactControl

/-! # The normalized equations for the quadratic correction

The unknown is Z in P = t k + t² Z. The prescribed metric is linear
in t. We divide the scalar constraint by -c t²/2 and the momentum
density by -2 t², using identities that also hold at t = 0. -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

def pos (k : Tensor R) (t : ℝ) (Z : Tensor R) := t • k + t^2 • Z

def scalarEq (h k : Tensor R) (c : ℝ) (F : ℝ → R) (t : ℝ) (Z : Tensor R) : R :=
  (-(2/c):ℝ) • (F t + change h c t (t • k) Z (t^2))

def shiftEq (h k : Tensor R) (t : ℝ) (Z : Tensor R) (j : I) : R :=
  divT chart Z j - (1/2:ℝ) • flux h (k + t • Z) j

def system (h k : Tensor R) (c : ℝ) (F : ℝ → R) (δ : ℝ) (X : Mat) : RHS :=
  (fun s => scalarEq h k c F (amp δ s) (X s),fun j s => shiftEq h k (amp δ s) (X s) j)

theorem scalar_initial (h k : Tensor R) (c : ℝ) (F : ℝ → R) (t : ℝ) :
    scalarEq h k c F t 0 = (-(2/c):ℝ) • F t := by
  simp only [scalarEq,change,kin_zero_left,kin_zero_right,smul_zero,add_zero,pair_zero,
    mul_zero,sub_zero]

theorem shift_initial (h k : Tensor R) (t : ℝ) (j : I) :
    shiftEq h k t 0 j = -((1/2:ℝ) • flux h k j) := by
  simp [shiftEq,divT]

theorem change_plus (h : Tensor R) (c t : ℝ) (A X Y : Tensor R) (a : ℝ) :
    change h c t A (X+Y) a = change h c t A X a + change h c t (A + a • X) Y a := by
  simp only [change,kin_add_left,kin_add_right,kin_scale_left,kin_scale_right,
    pair_add,mul_add,smul_add]
  abel

def increment (h k : Tensor R) (t : ℝ) (X Y : Tensor R) :=
  let q := (g (path h t)).q
  let P := pos k t X
  inv h t * (kin q P Y + kin q Y P + t^2 • kin q Y Y)

theorem scalar_step (h k : Tensor R) {c : ℝ} (hc : c ≠ 0) (F : ℝ → R) (t : ℝ)
    (e : (g (path h t)).q = delta + t • h) (X Y : Tensor R) :
    scalarEq h k c F t (X+Y) - scalarEq h k c F t X - pair delta Y =
      t • pair h Y - (2/c:ℝ) • increment h k t X Y := by
  have hq : change h c t (pos k t X) Y (t^2) =
      increment h k t X Y - (c/2:ℝ) • (pair delta Y + t • pair h Y) := by
    have hτ : pair (g (path h t)).q Y = pair delta Y + t • pair h Y :=
      by rw [e,add_pair,rate_pair]
    simp only [change,increment,hτ]
  rw [scalarEq,scalarEq,change_plus,← add_assoc,smul_add,add_sub_cancel_left,← pos,hq,
    neg_smul,smul_sub,smul_smul,show (2/c)*(c/2)=1 by field_simp,one_smul]
  abel

theorem shift_step (h k : Tensor R) (t : ℝ) (X Y : Tensor R) (j : I) :
    shiftEq h k t (X+Y) j - shiftEq h k t X j - divT chart Y j =
      -((1/2:ℝ) • flux h (t • Y) j) := by
  rw [shiftEq,shiftEq,div_add,Pi.add_apply,smul_add,← add_assoc,flux_right h (k+t • X),
    smul_add]
  abel

theorem scalar_recover (h k : Tensor R) {c : ℝ} (hc : c ≠ 0) (F : ℝ → R) (t : ℝ)
    (he : residual h c t (t • k) = t^2 • F t) (Y : Tensor R)
    (hy : scalarEq h k c F t Y = 0) : residual h c t (pos k t Y) = 0 := by
  have e := (smul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr (div_ne_zero (by norm_num) hc))
  rw [pos,residual_change,he,← smul_add,e,smul_zero]

theorem shift_recover {h k : Tensor R} (hk : Transverse k) (t : ℝ) {Y : Tensor R}
    (hs : Sym Y) (j : I) (hy : shiftEq h k t Y j = 0) :
    flux (delta + t • h) (pos k t Y) j = 0 := by
  have hm := sub_eq_zero.mp hy
  rw [pos,flux_right,flux_scale_right,flux_scale_right,flux_left,flux_left,
    flux_flat hk.sym,flux_flat hs,flux_scale_left,flux_scale_left,hk.div,Pi.zero_apply,hm,
    ← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,flux_right,flux_scale_right]
  rw [add_zero,neg_zero,zero_add,smul_smul,← sq,← smul_add]
  have e (a b : R) : a + (-(a+b)+b) = 0 := by abel
  rw [e,smul_zero]

#print axioms scalar_step
#print axioms scalar_recover
#print axioms shift_recover
end ADM.Quantum.LatticeExact
