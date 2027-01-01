import GowdyCauchyCone
import ConeWKBSafe
import GowdyGeometryPeriod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth representatives of the singular wave problem

At the slice s use the canonical data g = φ and p = s φ_t. The
Liouville data for y = √t φ are √s g and (p+g/2)/√s.
A smooth positive extension of the area coordinate is used only below ε.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Cone.KG Real Set
open scoped Interval ENat
set_option maxHeartbeats 700000

structure Data where
  g : ℝ → ℝ
  p : ℝ → ℝ
  g2 : ContDiff ℝ 2 g
  p1 : ContDiff ℝ 1 p

def Data.Circle (d : Data) : Prop :=
  Function.Periodic d.g (2*π) ∧ Function.Periodic d.p (2*π)

def Data.G (d : Data) (s : ℝ) (x : ℝ) : ℂ := ↑(√s * d.g x)
def Data.H (d : Data) (s : ℝ) (x : ℝ) : ℂ := ↑((d.p x + d.g x/2)/√s)

theorem Data.G_c2 (d : Data) (s : ℝ) : ContDiff ℝ 2 (d.G s) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul d.g2)

theorem Data.H_c1 (d : Data) (s : ℝ) : ContDiff ℝ 1 (d.H s) :=
  Complex.ofRealCLM.contDiff.comp
    ((d.p1.add ((d.g2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).div_const 2)).div_const _)

open Cone.Volume.WKB in
def guard (s ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  1 / (4 * (ε * safe ((s+q.1)/ε))^2)

variable {ε s t : ℝ}

open Cone.Volume.WKB in
theorem guard_c1 (s : ℝ) (he : 0 < ε) : ContDiff ℝ 1 (guard s ε) := by
  have h := safe_c2.comp (f := fun q : ℝ × ℝ => (s+q.1)/ε) (by fun_prop)
  unfold guard
  refine contDiff_const.div (contDiff_const.mul ((contDiff_const.mul
    (h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).pow 2)) ?_
  intro q
  have := safe_pos ((s+q.1)/ε)
  positivity

open Cone.Volume.WKB in
theorem guard_eq (he : 0 < ε) (q : ℝ × ℝ) (h : ε < s+q.1) :
    guard s ε q = 1/(4*(s+q.1)^2) := by
  rw [guard,safe_one ((one_le_div he).mpr h.le),mul_div_cancel₀ _ he.ne']

/-- Translate the auxiliary time origin to s and keep the real component. -/
def read (s : ℝ) (f : Cone.Field) (q : ℝ × ℝ) := (f (q.1-s,q.2)).re

theorem read_c2 (s : ℝ) {f : Cone.Field} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (read s f) :=
  Complex.reCLM.contDiff.comp (hf.comp (f := fun q : ℝ × ℝ => (q.1-s,q.2)) (by fun_prop))

theorem read_t (s : ℝ) {f : Cone.Field}
    (h : ∀ t x : ℝ, HasDerivAt (fun u => f (u,x)) (Cone.KG.dt f (t,x)) t) :
    Gowdy.dt (read s f) = read s (Cone.KG.dt f) := by
  funext p
  have ht := (h (p.1-s) p.2).scomp p.1 ((hasDerivAt_id' p.1).sub_const s)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 ht
  simpa only [Gowdy.dt, read, Function.comp_def, one_smul, Complex.reCLM_apply] using hr.deriv

theorem read_x (s : ℝ) {f : Cone.Field}
    (h : ∀ t x : ℝ, HasDerivAt (fun u => f (t,u)) (Cone.KG.dx f (t,x)) x) :
    Gowdy.dx (read s f) = read s (Cone.KG.dx f) := by
  funext p
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 (h (p.1-s) p.2)).deriv

def Data.piece (d : Data) (s ε : ℝ) : Gowdy.Field :=
  read s (evolution 1 (guard s ε) (d.G s) (d.H s))

namespace Data
variable (d : Data)

theorem piece_c2 (s : ℝ) (he : 0 < ε) : ContDiff ℝ 2 (d.piece s ε) :=
  read_c2 s (evolution_c2 1 (guard_c1 s he) (d.G_c2 s) (d.H_c1 s))

theorem piece_initial (s : ℝ) (he : 0 < ε) (x : ℝ) :
    d.piece s ε (s,x) = √s * d.g x ∧
    Gowdy.dt (d.piece s ε) (s,x) = (d.p x + d.g x/2)/√s := by
  have hf := evolution_c2 1 (guard_c1 s he) (d.G_c2 s) (d.H_c1 s)
  unfold piece
  rw [read_t s (has_dt hf)]
  simp only [read,sub_self,evolution_trace 1 (guard_c1 s he) (d.G_c2 s) (d.H_c1 s),
    evolution_velocity one_ne_zero (guard_c1 s he) (d.G_c2 s) (d.H_c1 s),
    G,H,Complex.ofReal_re,and_self]

theorem piece_eq (s : ℝ) (he : 0 < ε) (ht : ε < t) (x : ℝ) :
    Gowdy.dt (Gowdy.dt (d.piece s ε)) (t,x) =
      Gowdy.dx (Gowdy.dx (d.piece s ε)) (t,x) - 1/(4*t^2) * d.piece s ε (t,x) := by
  have hf := evolution_c2 1 (guard_c1 s he) (d.G_c2 s) (d.H_c1 s)
  unfold piece
  rw [read_t s (has_dt hf), read_t s (has_dtt hf), read_x s (has_dx hf), read_x s (has_dxx hf)]
  have hu : guard s ε (t-s,x) = 1/(4*t^2) := by
    rw [guard_eq he _ (by change ε < s+(t-s); linarith)]
    simp only [add_sub_cancel]
  simp only [read,evolution_eq one_ne_zero (guard_c1 s he) (d.G_c2 s) (d.H_c1 s),
    hu, Complex.ofReal_one,one_pow,one_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem piece_period (h : d.Circle) (s : ℝ) (he : 0 < ε) (t x : ℝ) :
    d.piece s ε (t,x+2*π) = d.piece s ε (t,x) := by
  have ht := evolution_period (d := 2*π) (guard_c1 s he) (d.G_c2 s) (d.H_c1 s)
    (fun _ => rfl) (fun u => by simp only [G,h.1 u]) (fun u => by simp only [H,h.1 u,h.2 u])
  exact congrArg Complex.re (congrFun ht (t-s,x))

end Data
#print axioms Data.G_c2
#print axioms Data.H_c1
#print axioms guard_c1
#print axioms guard_eq
#print axioms read_c2
#print axioms read_t
#print axioms read_x
#print axioms Data.piece_c2
#print axioms Data.piece_initial
#print axioms Data.piece_eq
#print axioms Data.piece_period
end ADM.Gowdy.Cauchy
