import HorizontalGaugeProducts
import HorizontalGaugeWords

/-! # Positive local scalar arithmetic in the original ADM region -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

def atQ (z : Q) (x : Point) : L →ₐ[ℝ] ℝ := (eval x).comp (region.read z)
def dotQ (z : Q) (x : Point) (h : Fields J) (a : L) :=
  eval x (region.velocity z a h)


theorem dot_add (z : Q) (x : Point) (h : Fields J) (a b : L) :
    dotQ z x h (a+b) = dotQ z x h a + dotQ z x h b := by
  rw [dotQ,Region.velocity_add,map_add]
  rfl

theorem dot_mul (z : Q) (x : Point) (h : Fields J) (a b : L) :
    dotQ z x h (a*b) = dotQ z x h a * atQ z x b + atQ z x a * dotQ z x h b := by
  rw [dotQ,Region.velocity_mul,map_add,map_mul,map_mul]
  rfl

def num (a : ℝ) : L := algebraMap ℝ L a

theorem num_val (z : Q) (x : Point) (c : ℝ) :
    atQ z x (num c) = c := (atQ z x).commutes c

theorem dot_num (z : Q) (x : Point) (h : Fields J) (c : ℝ) :
    dotQ z x h (num c) = 0 := by
  change eval x (region.velocity z (constR L c) h) = 0
  rw [Region.velocity_real,map_zero]

theorem dot_one (z : Q) (x : Point) (h : Fields J) : dotQ z x h 1 = 0 := by
  simpa only [num,map_one] using dot_num z x h 1

def Positive (a : L) := ∀ z x, 0 < atQ z x a

def reciprocal (a : L) (ha : Positive a) : L := (region.invRoot a ha)^2

theorem at_reciprocal (z : Q) (x : Point) (a : L) (ha : Positive a) :
    atQ z x (reciprocal a ha) = (atQ z x a)⁻¹ := by
  have hp : ∀ y, 0 < eval y (region.read z a) := ha z
  rw [reciprocal,map_pow,atQ,AlgHom.comp_apply,AlgHom.comp_apply,
    Region.read_root,Density.root_eval hp,inv_pow,Real.sq_sqrt (hp x).le]

theorem reciprocal_mul (a : L) (ha : Positive a) : reciprocal a ha * a = 1 := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  change atQ z x _ = atQ z x _
  rw [map_mul,at_reciprocal,inv_mul_cancel₀ (ha z x).ne',map_one]

theorem dot_reciprocal (z : Q) (x : Point) (h : Fields J) (a : L) (ha : Positive a) :
    dotQ z x h (reciprocal a ha) = -dotQ z x h a / (atQ z x a)^2 := by
  have e := congrArg (dotQ z x h) (reciprocal_mul a ha)
  rw [dot_mul,at_reciprocal,dot_one] at e
  have ht := (ha z x).ne'
  field_simp at e ⊢
  linarith

def sat (a : ℝ) := a/(1+a)
theorem sat_pos {a : ℝ} (ha : 0 < a) : 0 < sat a ∧ sat a ≤ 1 :=
  ⟨div_pos ha (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

def plus (a : L) (ha : Positive a) : Positive (1+a) := by
  intro z x
  rw [map_add,map_one]
  exact add_pos zero_lt_one (ha z x)

def compressed (a : L) (ha : Positive a) := a * reciprocal (1+a) (plus a ha)

theorem at_compressed (z : Q) (x : Point) (a : L) (ha : Positive a) :
    atQ z x (compressed a ha) = sat (atQ z x a) := by
  rw [compressed,map_mul,at_reciprocal,map_add,map_one,sat,div_eq_mul_inv]

theorem dot_compressed (z : Q) (x : Point) (h : Fields J) (a : L) (ha : Positive a) :
    dotQ z x h (compressed a ha) = dotQ z x h a / (1+atQ z x a)^2 := by
  rw [compressed,dot_mul,dot_reciprocal,at_reciprocal,dot_add,dot_one,zero_add,map_add,map_one]
  have hp := ha z x
  field_simp
  ring

#print axioms dot_reciprocal
#print axioms at_compressed
#print axioms dot_compressed
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
