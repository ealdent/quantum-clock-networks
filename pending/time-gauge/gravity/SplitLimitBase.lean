import SplitTranslation
import KernelControlWindows
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Classical stencil symbols on periodic grids. The positive linear size is
`N = n+1`. A canonical pair at a site is labelled `(a, false)` and `(a, true)`.
Every tree is finite before the limit is taken.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

abbrev Axis := Fin 3
abbrev Offset := Axis → ℤ
abbrev Site (n : ℕ) := Axis → ZMod (n+1)
abbrev Addr (n : ℕ) (κ : Type) := Site n × (κ × Bool)
abbrev Config (n : ℕ) (κ : Type) := Addr n κ → ℝ

def count (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ) ^ 3

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

theorem card_site (n : ℕ) : (Fintype.card (Site n) : ℝ) = count n := by
  simp [Site, Axis, ZMod.card, count]

variable {n : ℕ} {κ : Type}

/-- Ordinary derivative in a single site coordinate. -/
def coord [DecidableEq κ] (F : Config n κ → ℝ) (a : Addr n κ) (x : Config n κ) : ℝ :=
  deriv (fun t : ℝ => F (fun b => x b + t * (if b = a then 1 else 0))) 0

/-- Site Poisson bracket in terms of ordinary coordinate derivatives. -/
def poisson [Fintype κ] [DecidableEq κ] (F G : Config n κ → ℝ) (x : Config n κ) : ℝ :=
  count n * ∑ s : Site n, ∑ a : κ,
    (coord F (s, a, false) x * coord G (s, a, true) x -
     coord F (s, a, true) x * coord G (s, a, false) x)

def mesh (n : ℕ) : ℝ := 2 * Real.pi / ((n+1 : ℕ) : ℝ)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_div_atTop _

def offset (n : ℕ) (k : Offset) : Point := fun i => mesh n * (k i : ℝ)

theorem offset_neg (n : ℕ) (k : Offset) : offset n (-k) = -offset n k := by
  ext i
  simp [offset]

/-- The integer moves can grow as long as their physical displacement vanishes. -/
structure Near where
  steps : ℕ → Offset
  small : Tendsto (fun n => offset n (steps n)) atTop (𝓝 0)

def Near.fixed (k : Offset) : Near where
  steps _ := k
  small := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [offset] using mesh_zero.mul_const (k i : ℝ)

def Near.back (u : Near) : Near where
  steps n := -u.steps n
  small := by simpa only [offset_neg, neg_zero] using u.small.neg

/-- A centered derivative uses a positive grid radius, also allowed to vary. -/
structure Radius where
  steps : ℕ → ℕ
  pos : ∀ n, 0 < steps n
  small : Tendsto (fun n => mesh n * (steps n : ℝ)) atTop (𝓝 0)

def Radius.fixed (r : ℕ) (hr : 0 < r) : Radius where
  steps _ := r
  pos _ := hr
  small := by simpa using mesh_zero.mul_const (r : ℝ)

def Radius.h (r : Radius) (n : ℕ) : ℝ := mesh n * (r.steps n : ℝ)

theorem Radius.h_pos (r : Radius) (n : ℕ) : 0 < r.h n :=
  mul_pos (mesh_pos n) (by exact_mod_cast r.pos n)

inductive Op where
  | move (u : Near)
  | diff (i : Axis) (r : Radius) (neg : Bool := false)
  /-- Signed one-step difference with positive continuum orientation before the sign flag. -/
  | edge (i : Axis) (back : Bool) (neg : Bool := false)

def Op.adj : Op → Op
  | .move u => .move u.back
  | .diff i r b => .diff i r (!b)
  | .edge i b s => .edge i (!b) (!s)

inductive Expr (ι : Type) where
  | coeff (f : R)
  | field (j : ι)
  | add (p q : Expr ι)
  | sub (p q : Expr ι)
  | mul (p q : Expr ι)
  | step (o : Op) (p : Expr ι)

inductive Tree (κ : Type) where
  | leaf (e : Expr (κ × Bool))
  | fork (l r : Tree κ)

#print axioms count_pos
#print axioms card_site
#print axioms mesh_pos
#print axioms mesh_zero
#print axioms offset_neg
#print axioms Near.fixed
#print axioms Near.back
#print axioms Radius.fixed
#print axioms Radius.h_pos

end ADM.SplitLimit
