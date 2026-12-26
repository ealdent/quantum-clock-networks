import Formal.ClockResidentProbe

/-! A single fixed change of basis at a cell. Its matrix is
(Z_flag + X_flag H_parity)/√2. This exchanges the detector and Z on
the flag. No initialized detector qubit or choice based on a flag
elsewhere is needed. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Axes
open StillGround Finset ComplexConjugate
variable {n : ℕ}

def fixed (i : Fin n) : Port n := ⟨fun _ => i,fun _ => rfl⟩

abbrev V (n : ℕ) := Point n → ℂ
def Z (i : Fin n) (f : V n) (z : Point n) := sign (z.1 i) * f z
def rotate (i : Fin n) (f : V n) (z : Point n) :=
  (q:ℂ) * (Z i f z + (fixed i).O f z)

theorem anticommute (i : Fin n) (f : V n) :
    (fixed i).O (Z i f) = -Z i ((fixed i).O f) := by
  funext z
  have e (t : Bool) : sign (((fixed i).target t z).1 i) = -sign (z.1 i) := by
    simp only [Port.target,fixed,StillGround.flip,if_true]
    cases z.1 i <;> simp [sign]
  simp only [Port.O,Z,e,Pi.neg_apply]
  ring

theorem swap_axes (i : Fin n) (f : V n) :
    rotate i ((fixed i).O f) = Z i (rotate i f) := by
  funext z
  rw [rotate, Port.square]
  simp only [Z,rotate]
  have e := sign_sq (z.1 i)
  calc
    _ = (q:ℂ) * (sign (z.1 i) * (fixed i).O f z + (sign (z.1 i) * sign (z.1 i)) * f z) := by
      rw [e,one_mul]
    _ = _ := by ring

theorem square (i : Fin n) (f : V n) : rotate i (rotate i f) = f := by
  funext z
  have t : (fixed i).O (rotate i f) z =
      (q:ℂ) * ((fixed i).O (Z i f) z + (fixed i).O ((fixed i).O f) z) := by
    simp only [Port.O,rotate]
    ring
  rw [rotate,t,Port.square,anticommute]
  simp only [Pi.neg_apply,Z,rotate]
  calc
    _ = (q:ℂ) * q * (sign (z.1 i) * sign (z.1 i) + 1) * f z := by ring
    _ = _ := by rw [scale,sign_sq]; ring

theorem symmetric (i : Fin n) (f g : V n) :
    Law.inner f (rotate i g) = Law.inner (rotate i f) g := by
  have a : Law.inner f (Z i g) = Law.inner (Z i f) g := by
    apply sum_congr rfl
    intro z _
    simp [Z]
    ring
  have b := (fixed i).symmetric f g
  calc
    _ = (q:ℂ) * (Law.inner f (Z i g) + Law.inner f ((fixed i).O g)) := by
      simp only [Law.inner,rotate,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [a,b]
      simp only [Law.inner,rotate,map_mul,map_add,Complex.conj_ofReal,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem norm (i : Fin n) (f : V n) : Law.mass (rotate i f) = Law.mass f := by
  apply Complex.ofReal_injective
  rw [← Law.norm,← Law.norm,← symmetric,square]

theorem unchanged {i j : Fin n} (h : i ≠ j) (t : Bool) (z : Point n) :
    ((fixed i).target t z).1 j = z.1 j ∧
    (fixed j).parity ((fixed i).target t z) = (fixed j).parity z := by
  cases t <;> simp [Port.target,Port.parity,fixed,StillGround.flip,Ne.symm h]

theorem separate (i j : Fin n) (a b : Bool) (z : Point n) :
    (fixed i).target a ((fixed j).target b z) = (fixed j).target b ((fixed i).target a z) := by
  have flip_eq (x : Mask n) : StillGround.flip i (StillGround.flip j x) =
      StillGround.flip j (StillGround.flip i x) := by
    funext k
    by_cases e : k = i <;> by_cases h : k = j <;> simp [StillGround.flip,e,h] <;> grind
  cases a <;> cases b <;> simp [Port.target,fixed,flip_eq]

theorem commute_z {i j : Fin n} (h : i ≠ j) (f : V n) :
    rotate i (Z j f) = Z j (rotate i f) := by
  funext z
  simp only [rotate,Z,Port.O,(unchanged h _ z).1]
  ring

theorem commute_o {i j : Fin n} (h : i ≠ j) (f : V n) :
    rotate i ((fixed j).O f) = (fixed j).O (rotate i f) := by
  funext z
  simp only [rotate,Z,Port.O,separate i j,(unchanged h _ z).2,
    (unchanged h.symm _ z).2,(unchanged h.symm _ z).1]
  ring

theorem commute {i j : Fin n} (h : i ≠ j) (f : V n) :
    rotate i (rotate j f) = rotate j (rotate i f) := by
  funext z
  rw [show rotate j (rotate i f) z =
    (q:ℂ) * (Z j (rotate i f) z + (fixed j).O (rotate i f) z) from rfl,
    ← commute_z h, ← commute_o h]
  simp only [rotate,Port.O,Z]
  ring

end ClockNetwork.Resident.Ring.Axes
