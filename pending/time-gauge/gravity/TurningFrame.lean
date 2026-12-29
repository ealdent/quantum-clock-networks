import FluxSectors

/-! A nondegenerate, spatially varying family on the three-torus.
Two columns rotate once in the z direction. The third carries a
nonzero period. This is an exact example, not a truncation used to
derive the field equations or to impose the constraints. -/
noncomputable section
open Electric FieldTest
namespace TorusSpace.Turning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

def U : Vec R := ![cs 2, sn 2, 0]
def V : Vec R := ![-sn 2, cs 2, 0]
def Z : Vec R := ![0, 0, 1]

theorem rot_U : chart.negCurl U = U := by
  funext i
  fin_cases i <;> simp [Electric.Chart.negCurl, U, d_cs, d_sn]

theorem rot_V : chart.negCurl V = V := by
  funext i
  fin_cases i <;> simp [Electric.Chart.negCurl, V, d_cs, d_sn]

def A := chart.rot U
def B := chart.rot V
def D : chart.Flux := ⟨Z, by
  change chart.div Z = 0
  simp [Electric.Chart.div, Z, Fin.sum_univ_three]⟩

@[simp] theorem A_val : A.val = U := rot_U
@[simp] theorem B_val : B.val = V := rot_V
@[simp] theorem D_val : D.val = Z := rfl

theorem A_exact : chart.Exact A := ⟨U, rfl⟩
theorem B_exact : chart.Exact B := ⟨V, rfl⟩

private theorem trig1 {S : Type} [CommRing S] (a b : S) (h : a ^ 2 + b ^ 2 = 1) :
    b * b - a * -a = 1 := by linear_combination h

private theorem trig2 {S : Type} [CommRing S] (a b : S) (h : a ^ 2 + b ^ 2 = 1) :
    b * b + a * a = 1 := by linear_combination h

theorem UV : cross U V = Z := by
  funext i
  fin_cases i <;> simp [U, V, Z, cross]
  exact trig1 _ _ (circle 2)

theorem VZ : cross V Z = U := by
  funext i
  fin_cases i <;> simp [U, V, Z, cross]

theorem ZU : cross Z U = V := by
  funext i
  fin_cases i <;> simp [U, V, Z, cross]

theorem AA : integral.link A A = 1 := by
  rw [show A = chart.rot U from rfl, integral.link_rot U (F := chart.rot U) A_exact, show (chart.rot U).val = U from rot_U]
  have h : dot U U = 1 := by
    simp [dot, U]
    exact trig2 _ _ (circle 2)
  rw [h]
  exact avg_one

private theorem trig3 {S : Type} [CommRing S] (a b : S) (h : a ^ 2 + b ^ 2 = 1) :
    -a * -a + b * b = 1 := by linear_combination h

theorem BB : integral.link B B = 1 := by
  rw [show B = chart.rot V from rfl, integral.link_rot V (F := chart.rot V) B_exact, show (chart.rot V).val = V from rot_V]
  have h : dot V V = 1 := by
    simp [dot, V]
    exact trig3 _ _ (circle 2)
  rw [h]
  exact avg_one

theorem AB : chart.twist 1 A B = 0 := by
  rw [← chart.rot_twist, A_val, B_val, UV, one_smul]
  apply Subtype.ext
  change chart.negCurl Z = 0
  funext i
  fin_cases i <;> simp [Electric.Chart.negCurl, Z]

theorem BD : chart.twist 1 B D = A := by
  rw [← chart.rot_twist, B_val, D_val, VZ, one_smul]
  rfl

theorem DA : chart.twist 1 D A = B := by
  rw [← chart.rot_twist, D_val, A_val, ZU, one_smul]
  rfl

def frame (a b : ℝ) : chart.Triad := (a • A, b • B, D)

def first : Point := ![1,0,0]
def second : Point := ![0,1,0]
theorem first_unit : dot first first = 1 := by simp [dot, first]
theorem second_unit : dot second second = 1 := by simp [dot, second]

theorem mix_first (e : chart.Triad) : chart.mix first e = e.1 := by
  rw [chart.mix_eq]
  simp [first]

theorem mix_second (e : chart.Triad) : chart.mix second e = e.2.1 := by
  rw [chart.mix_eq]
  simp [second]

theorem first_exact (a b : ℝ) : chart.Exact (chart.mix first (frame a b)) := by
  rw [mix_first]
  exact (LinearMap.range chart.rot).smul_mem a A_exact

theorem second_exact (a b : ℝ) : chart.Exact (chart.mix second (frame a b)) := by
  rw [mix_second]
  exact (LinearMap.range chart.rot).smul_mem b B_exact

theorem reading_first (a b : ℝ) : (integral.clock first).ev (frame a b) = a ^ 2 / 2 := by
  rw [Electric.Chart.Integral.clock, integral.entry_ev, mix_first]
  change (2 : ℝ)⁻¹ * integral.link (a • A) (a • A) = _
  rw [map_smul, map_smul, LinearMap.smul_apply, AA, smul_eq_mul, smul_eq_mul]
  ring

theorem reading_second (a b : ℝ) : (integral.clock second).ev (frame a b) = b ^ 2 / 2 := by
  rw [Electric.Chart.Integral.clock, integral.entry_ev, mix_second]
  change (2 : ℝ)⁻¹ * integral.link (b • B) (b • B) = _
  rw [map_smul, map_smul, LinearMap.smul_apply, BB, smul_eq_mul, smul_eq_mul]
  ring

theorem compare (a b : ℝ) :
    (integral.offset first second).ev (frame a b) = (b ^ 2 - a ^ 2) / 2 := by
  rw [integral.offset_ev, reading_first, reading_second]
  ring

theorem det (a b : ℝ) : chart.det (frame a b) = scalar (a*b) := by
  have h {S : Type} [CommRing S] [Algebra ℝ S] (X Y W : Vec S) :
      triple (a • X) (b • Y) W = (a*b) • triple X Y W := by
    simp only [triple, dot, cross, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Algebra.smul_def, map_mul]
    ring
  change triple (a • A.val) (b • B.val) D.val = _
  rw [A_val, B_val, D_val, h, triple, UV, show dot Z Z = 1 by simp [dot, Z]]
  exact (Algebra.algebraMap_eq_smul_one (a*b)).symm

theorem motion (a b : ℝ) : (chart.normal 1).ev (frame a b) = (b • A, a • B, 0) := by
  rw [chart.normal_ev]
  simp only [frame, map_smul, LinearMap.smul_apply, AB, BD, DA, smul_zero]

theorem constant_lapse (a b l : ℝ) : (chart.normal (scalar l)).ev (frame a b) =
    ((l*b) • A, (l*a) • B, 0) := by
  have h (E F : chart.Flux) : chart.twist (scalar l) E F = l • chart.twist 1 E F := by
    rw [← chart.rot_twist, ← chart.rot_twist, one_smul, ← map_smul]
    exact congrArg chart.rot (IsScalarTower.algebraMap_smul R l (cross E.val F.val))
  rw [chart.normal_ev]
  simp only [frame, h, map_smul, LinearMap.smul_apply, AB, BD, DA, smul_zero, mul_smul]
  rw [smul_comm b l]

#print axioms reading_first
#print axioms reading_second
#print axioms compare
#print axioms det
#print axioms constant_lapse
end TorusSpace.Turning
