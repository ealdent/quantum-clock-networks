import ADMLocalMetric

/-! # A family of local scalar phases on the full ADM domain

The unit pair has angle arctan of the scalar. Powers are defined
algebraically, so the labels remain inside the local density algebra.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000

def f : L := 1 + scalar^2

theorem f_pos (z : Q) (x : Point) : 0 < eval x (region.read z f) := by
  simp only [f,map_add,map_one,map_pow]
  positivity

def c : L := region.invRoot f f_pos
def s : L := scalar*c

theorem c_sq : c^2*f = 1 := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  rw [map_mul,map_pow,map_one,map_mul,map_pow,map_one,c,Region.read_root,
    Density.root_eval (f_pos z),inv_pow,Real.sq_sqrt (f_pos z x).le,inv_mul_cancel₀ (f_pos z x).ne']

theorem unit : c^2+s^2 = 1 := by
  rw [s,← c_sq,f]
  ring

def power : ℕ → L × L
  | 0 => (1,0)
  | n+1 => ((power n).1*c-(power n).2*s,(power n).2*c+(power n).1*s)

def cn (n : ℕ) := (power n).1
def sn (n : ℕ) := (power n).2

theorem cn_zero : cn 0 = 1 := rfl
theorem sn_zero : sn 0 = 0 := rfl
theorem cn_succ (n : ℕ) : cn (n+1) = cn n*c-sn n*s := rfl
theorem sn_succ (n : ℕ) : sn (n+1) = sn n*c+cn n*s := rfl

theorem unit_pow (n : ℕ) : cn n^2+sn n^2 = 1 := by
  induction n with
  | zero => simp [cn_zero,sn_zero]
  | succ n h =>
    rw [cn_succ,sn_succ]
    calc
      _ = (cn n^2+sn n^2)*(c^2+s^2) := by ring
      _ = _ := by rw [h,unit,one_mul]

def Cn (n : ℕ) := f*cn n
def Sn (n : ℕ) := f*sn n
def dCn (n : ℕ) := 2*scalar*cn n - (n:L)*sn n
def dSn (n : ℕ) := 2*scalar*sn n + (n:L)*cn n

theorem norm_sq (n : ℕ) : Cn n^2 + Sn n^2 = f^2 := by
  unfold Cn Sn
  calc
    _ = f^2*(cn n^2+sn n^2) := by ring
    _ = _ := by rw [unit_pow,mul_one]

theorem slope_sq (n : ℕ) : dCn n^2 + dSn n^2 = 4*scalar^2+(n:L)^2 := by
  unfold dCn dSn
  calc
    _ = (4*scalar^2+(n:L)^2)*(cn n^2+sn n^2) := by ring
    _ = _ := by rw [unit_pow,mul_one]

theorem dot (n : ℕ) : Cn n*dCn n + Sn n*dSn n = 2*scalar*f := by
  unfold Cn Sn dCn dSn
  calc
    _ = 2*scalar*f*(cn n^2+sn n^2) := by ring
    _ = _ := by rw [unit_pow,mul_one]

theorem wedge (n : ℕ) : Cn n*dSn n - Sn n*dCn n = (n:L)*f := by
  unfold Cn Sn dCn dSn
  calc
    _ = (n:L)*f*(cn n^2+sn n^2) := by ring
    _ = _ := by rw [unit_pow,mul_one]

#print axioms f_pos
#print axioms c_sq
#print axioms unit_pow
#print axioms norm_sq
#print axioms slope_sq
#print axioms dot
#print axioms wedge
end ADM.Quantum.InvariantPhase
