import SplitLimitRealize
import SplitLimitSymbol

/-!
The continuum bracket uses the unique smooth gradients representing
directional derivatives against all smooth periodic tests.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

def Represents (F : (ι → R) → ℝ) (x : ι → R) (j : ι) (g : R) : Prop :=
  ∀ φ : R, HasDerivAt (fun t => F (Expr.variation x j φ t)) (avg (g * φ)) 0

theorem Represents.unique {F : (ι → R) → ℝ} {x : ι → R} {j : ι} {g h : R}
    (hg : Represents F x j g) (hh : Represents F x j h) : g = h := by
  have he := (hg (g-h)).unique (hh (g-h))
  have hz : avg ((g-h)*(g-h)) = 0 := by
    rw [sub_mul, map_sub, he, sub_self]
  apply eval_ext
  intro y
  by_contra hne
  have hp := avg_pos_of_point ((g-h)*(g-h))
    (fun x => by rw [map_mul]; exact mul_self_nonneg _) y
    (by rw [map_mul, map_sub]; exact mul_self_pos.mpr (sub_ne_zero.mpr hne))
  exact hp.ne' hz

open Classical in
/-- On this domain existence and uniqueness are proved for every subtree. -/
def gradient (F : (ι → R) → ℝ) (x : ι → R) (j : ι) : R :=
  if h : ∃ g, Represents F x j g then h.choose else 0

theorem Represents.gradient_eq {F : (ι → R) → ℝ} {x : ι → R} {j : ι} {g : R}
    (hg : Represents F x j g) : gradient F x j = g := by
  have h : ∃ a, Represents F x j a := ⟨g,hg⟩
  rw [gradient, dif_pos h]
  exact Represents.unique h.choose_spec hg

theorem Expr.represents (e : Expr ι) (x : ι → R) (j : ι) :
    Represents (e.functional torusModel) x j ((e.euler j).value torusModel x) :=
  fun φ => e.derivative torusModel torus_parts x j φ

variable [Fintype κ]

def continuumPoisson (F G : (κ × Bool → R) → ℝ) (x : κ × Bool → R) : ℝ :=
  avg (∑ a : κ,
    (gradient F x (a,false) * gradient G x (a,true) -
     gradient F x (a,true) * gradient G x (a,false)))

theorem Expr.continuum_bracket (e f : Expr (κ × Bool)) :
    continuumPoisson (e.functional torusModel) (f.functional torusModel) =
      (e.bracket f).functional torusModel := by
  funext x
  rw [continuumPoisson, functional, value_bracket]
  simp only [fun j => (e.represents x j).gradient_eq, fun j => (f.represents x j).gradient_eq]
  rfl

/-- Recursive continuum bracket, evaluated independently of the grid. -/
def Tree.continuum : Tree κ → (κ × Bool → R) → ℝ
  | .leaf e => e.functional torusModel
  | .fork l r => continuumPoisson l.continuum r.continuum

theorem Tree.continuum_expansion (t : Tree κ) :
    t.continuum = t.expansion.functional torusModel := by
  induction t with
  | leaf _ => rfl
  | fork l r hl hr => rw [continuum, hl, hr, Expr.continuum_bracket, expansion]

theorem Tree.represents (t : Tree κ) (x : κ × Bool → R) (j : κ × Bool) :
    Represents t.continuum x j ((t.expansion.euler j).value torusModel x) := by
  rw [continuum_expansion]
  exact t.expansion.represents x j

theorem Tree.has_unique_gradient (t : Tree κ) (x : κ × Bool → R) (j : κ × Bool) :
    ∃! g, Represents t.continuum x j g :=
  ⟨_, t.represents x j, fun _ h => h.unique (t.represents x j)⟩

#print axioms Represents.unique
#print axioms Represents.gradient_eq
#print axioms Expr.represents
#print axioms Expr.continuum_bracket
#print axioms Tree.continuum_expansion
#print axioms Tree.represents
#print axioms Tree.has_unique_gradient

end ADM.SplitLimit
