import LapseCapEnsemble

/-! # Bounded polynomial measurements of concentration -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

/-- A polynomial and its formal derivative. The constructors build
finite sums and multiplication by the coordinate. -/
inductive Poly : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | const (c : ℝ) : Poly (fun _ => c) (fun _ => 0)
  | add {f f' g g'} : Poly f f' → Poly g g' →
      Poly (fun x => f x + g x) (fun x => f' x + g' x)
  | shift {f f'} : Poly f f' →
      Poly (fun x => x * f x) (fun x => f x + x * f' x)

variable {f f' g g' : ℝ → ℝ}

theorem Poly.scale (h : Poly f f') (c : ℝ) :
    Poly (fun x => c * f x) (fun x => c * f' x) := by
  induction h with
  | const t => simpa only [mul_zero] using Poly.const (c*t)
  | add _ _ ha hb => simpa only [mul_add] using ha.add hb
  | shift _ ih =>
    convert ih.shift using 1 <;> funext x <;> ring

theorem Poly.var : Poly (fun x => x) (fun _ => 1) := by
  simpa only [mul_one,mul_zero,add_zero] using (Poly.const 1).shift

theorem Poly.mul (h : Poly f f') (k : Poly g g') :
    Poly (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) := by
  induction h with
  | const t => simpa only [zero_mul,zero_add] using k.scale t
  | add _ _ ha hb => convert ha.add hb using 1 <;> funext x <;> ring
  | shift _ ih => convert ih.shift using 1 <;> funext x <;> ring

def clamp : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | n+1 => fun x => clamp n x * (1 - (clamp n x)^2 / 3)

def slope : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => slope n x * (1 - (clamp n x)^2)

theorem clamp_poly (n : ℕ) : Poly (clamp n) (slope n) := by
  induction n with
  | zero => exact Poly.var
  | succ n ih =>
    convert ih.add (((ih.mul ih).mul ih).scale (-1/3)) using 1 <;>
      funext x <;>
      (first | rw [clamp] | rw [slope]) <;> ring
#print axioms Poly.scale
#print axioms Poly.var
#print axioms Poly.mul
#print axioms clamp_poly

end ADM.LapseShell.One
