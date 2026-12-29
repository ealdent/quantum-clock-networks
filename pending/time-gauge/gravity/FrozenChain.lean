import FrozenDirections

/-!
# Chain rule with varying frozen directions

A polynomial has two sources of variation. The values assigned to
the atoms vary along the configuration curve. The real literals
introduced by earlier frozen derivatives vary as well. We track these
two contributions separately, without differentiating a higher jet
of a single local atom.
-/

noncomputable section
namespace Wheeler
namespace Poly
variable {L : Type}

/-- A polynomial path with varying literals and fixed atomic labels.
The second argument records just the derivative of the coefficients.
Its presentation may change if all scalar evaluations agree. -/
inductive Path : (ℝ → Poly L) → Poly L → Prop
  | lit {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
      Path (fun t => Poly.lit (f t)) (Poly.lit d)
  | atom (a : L) : Path (fun _ => Poly.atom a) (Poly.lit 0)
  | add {f g : ℝ → Poly L} {d e : Poly L} (hf : Path f d) (hg : Path g e) :
      Path (fun t => Poly.add (f t) (g t)) (Poly.add d e)
  | mul {f g : ℝ → Poly L} {d e : Poly L} (hf : Path f d) (hg : Path g e) :
      Path (fun t => Poly.mul (f t) (g t)) (Poly.add (Poly.mul d (g 0)) (Poly.mul (f 0) e))
  | congr {f : ℝ → Poly L} {d e : Poly L} (hf : Path f d) (he : ∀ x, ev x d = ev x e) :
      Path f e

theorem Path.const (F : Poly L) : Path (fun _ => F) (.lit 0) := by
  induction F with
  | lit r => exact .lit (hasDerivAt_const 0 r)
  | atom a => exact .atom a
  | add f g hf hg => exact (hf.add hg).congr (by simp)
  | mul f g hf hg => exact (hf.mul hg).congr (by simp)

variable {f : ℝ → Poly L} {d : Poly L}

/-- Differentiate the replacement itself, then the polynomial in
which the replacement is made. -/
theorem Path.freeze_at (h : Path f d) {x : ℝ → L → ℝ} {dx : L → ℝ}
    (hx : ∀ a, HasDerivAt (fun t => x t a) (dx a) 0) :
    Path (fun t => freeze (x t) (f t)) (.add (freeze dx (f 0)) (freeze (x 0) d)) := by
  induction h with
  | lit =>
    exact (Path.lit (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr (by simp)
  | atom a => exact (Path.lit (hx a)).congr (by simp)
  | add _ _ hf hg => exact (hf.add hg).congr (by intro y; simp; ring)
  | mul hf hg ih ij =>
    exact ((ih.mul hg).add (hf.mul ij)).congr (by intro y; simp; ring)
  | @congr f d e hf he ih =>
    exact ih.congr fun y => by rw [ev_add, ev_add, freeze_congr y (x 0) he]

theorem Path.deriv (h : Path f d) {x : ℝ → L → ℝ} {dx : L → ℝ}
    (hx : ∀ a, HasDerivAt (fun t => x t a) (dx a) 0) :
    HasDerivAt (fun t => ev (x t) (f t))
      (ev (x 0) d + ev (x 0) (freeze dx (f 0))) 0 := by
  induction h with
  | lit h => simpa using h
  | atom a => simpa using hx a
  | add _ _ hf hg =>
    convert hf.add hg using 1
    simp only [ev_add, freeze_add]
    ring
  | mul _ _ hf hg =>
    convert hf.mul hg using 1
    simp only [ev_add, ev_mul, freeze_mul]
    ring
  | congr _ he ih => rwa [← he]

end Poly

namespace Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (v w : V) (vs : List V) (F : Poly L)

/-- Variation of a single direction coefficient. -/
def hessAt (a : L) := C.pair (C.hessian q a v) w

/-- Each term replaces exactly one frozen direction by its variation. -/
def coeffChange : List V → Poly L → Poly L
  | [], _ => lit 0
  | u :: us, G => add (freeze (C.hessAt q v u) (C.frozen q us G))
      (freeze (C.dirAt q u) (coeffChange us G))

theorem frozen_path :
    Path (fun t => C.frozen (C.vary q v t) vs F) (C.coeffChange q v vs F) := by
  induction vs with
  | nil => exact Path.const F
  | cons u us ih =>
    have h := ih.freeze_at (x := fun t => C.dirAt (C.vary q v t) u)
      (dx := C.hessAt q v u) (fun a => C.dmom q v a u)
    simpa only [C.start, coeffChange, frozen_cons] using h

theorem frozen_chain :
    HasDerivAt (fun t => C.val (C.vary q v t) (C.frozen (C.vary q v t) vs F))
      (C.val q (C.coeffChange q v vs F) + C.val q (C.frozen q (v :: vs) F)) 0 := by
  have h := (C.frozen_path q v vs F).deriv (x := fun t => C.value (C.vary q v t))
    (dx := C.dirAt q v) (C.dval q v)
  simpa only [val, C.start, frozen_cons] using h

theorem val_hessAt :
    C.val q (freeze (C.hessAt q v w) F) = C.pair (C.diagonal q F v) w := by
  induction F with
  | lit => simp [val, diagonal]
  | atom => rfl
  | add _ _ hf hg =>
    unfold val at *
    simp only [freeze_add, ev_add, diagonal, map_add, LinearMap.add_apply, hf, hg]
  | mul _ _ hf hg =>
    unfold val at *
    simp only [freeze_mul, ev_add, ev_mul, diagonal, val, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf, hg]
    ring

#print axioms Poly.Path.freeze_at
#print axioms Poly.Path.deriv
#print axioms frozen_chain
#print axioms val_hessAt
end Calculus
end Wheeler
