import KernelTraceTorus
import KernelControl

/-! # Polynomial dependence of a two-point energy on the configuration

A row of the regular Hessian is a sum of separated local products
with integrated polynomial coefficients. This structure is preserved
by spatial derivatives and products, so both integrations stay inside
the original polynomial domain.
-/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 800000

def Scalar (s : Q → ℝ) : Prop := ∃ p : Poly L, ∀ z, region.calculus.val z p = s z

namespace Scalar
variable {s t : Q → ℝ}

theorem constant (c : ℝ) : Scalar (fun _ => c) := ⟨.lit c, fun _ => rfl⟩

theorem val (p : Poly L) : Scalar (fun z => region.calculus.val z p) := ⟨p, fun _ => rfl⟩

theorem avg (a : L) : Scalar (fun z => TorusSpace.avg (region.read z a)) :=
  ⟨.atom a, fun _ => rfl⟩

theorem add (hs : Scalar s) (ht : Scalar t) : Scalar (fun z => s z + t z) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  exact ⟨.add p q, fun z => congrArg₂ (· + ·) (hp z) (hq z)⟩

theorem mul (hs : Scalar s) (ht : Scalar t) : Scalar (fun z => s z * t z) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  exact ⟨.mul p q, fun z => congrArg₂ (· * ·) (hp z) (hq z)⟩

theorem sq (hs : Scalar s) : Scalar (fun z => (s z)^2) := by
  simpa only [pow_two] using hs.mul hs

theorem sum {ι : Type} (a : Finset ι) (f : ι → Q → ℝ) (h : ∀ i, Scalar (f i)) :
    Scalar (fun z => ∑ i ∈ a, f i z) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant 0
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem wave (hs : Scalar s) : ∃ p : Wave, ∀ z, p.val z = (s z : ℂ) := by
  obtain ⟨p,hp⟩ := hs
  refine ⟨region.realWave p,fun z => ?_⟩
  change (region.calculus.val z p : ℂ) + Complex.I * ((0:ℝ):ℂ) = _
  rw [hp,Complex.ofReal_zero,mul_zero,add_zero]

end Scalar

/-- Finite linear combinations of local fields with integrated coefficients. -/
inductive LocalSum : (Q → R) → Prop
  | read (a : L) : LocalSum (fun z => region.read z a)
  | add {f g : Q → R} (h : LocalSum f) (k : LocalSum g) : LocalSum (fun z => f z + g z)
  | scale {s : Q → ℝ} {f : Q → R} (hs : Scalar s) (h : LocalSum f) :
      LocalSum (fun z => s z • f z)

private theorem d_scale (i : Fin 3) (c : ℝ) (f : R) :
    chart.d i (c • f) = c • chart.d i f :=
  (chart.d i).toLinearMap.map_smul c f

namespace LocalSum
variable {f g : Q → R}

theorem zero : LocalSum (fun _ => 0) := by
  simpa only [map_zero] using read 0

theorem mul (hf : LocalSum f) (hg : LocalSum g) : LocalSum (fun z => f z * g z) := by
  induction hf with
  | read a =>
    induction hg with
    | read b => simpa only [map_mul] using read (a*b)
    | add _ _ h k => simp only [mul_add]; exact h.add k
    | scale s _ h => simp only [mul_smul_comm]; exact scale s h
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | scale s _ h => simp only [smul_mul_assoc]; exact scale s h

theorem d (hf : LocalSum f) (i : Fin 3) :
    LocalSum (fun z => chart.d i (f z)) := by
  induction hf with
  | read a => simpa only [Region.read_diff] using read (region.diff i a)
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale s _ h => simp only [d_scale]; exact scale s h

theorem mean (hf : LocalSum f) : Scalar (fun z => avg (f z)) := by
  induction hf with
  | read a => exact Scalar.avg a
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale s _ h => simp only [map_smul,smul_eq_mul]; exact s.mul h

theorem grad (p : Poly L) (i : J) :
    LocalSum (fun z => region.calculus.grad z p i) := by
  induction p with
  | lit _ => exact zero
  | atom a => exact read (region.momenta a i)
  | add _ _ h k => exact h.add k
  | mul a b h k => exact (scale (Scalar.val b) h).add (scale (Scalar.val a) k)

theorem symbol (N : R) (i j : J) :
    LocalSum (fun z => (kernel N).A z (Pi.single j 1) i) := by
  have e (z : Q) := congrFun ((kernel N).read z (region.formLine (Pi.single j 1))) i
  have hr : (fun z => (kernel N).A z (Pi.single j 1) i) =
      (fun z => region.read z ((kernel N).act (region.formLine (Pi.single j 1)) i)) :=
    funext fun z => (e z).symm
  rw [hr]
  exact read _

end LocalSum

/-- Finite separated regular kernels. The first spatial argument is
on the cover and the second is retained as a smooth periodic field. -/
inductive Rows : (Q → Point → R) → Prop
  | sep {f g : Q → R} (h : LocalSum f) (k : LocalSum g) :
      Rows (fun z x => eval x (f z) • g z)
  | add {F G : Q → Point → R} (h : Rows F) (k : Rows G) :
      Rows (fun z x => F z x + G z x)
  | scale {s : Q → ℝ} {F : Q → Point → R} (hs : Scalar s) (h : Rows F) :
      Rows (fun z x => s z • F z x)

namespace Rows
variable {F G : Q → Point → R}

theorem zero : Rows (fun _ _ => 0) := by
  simpa only [map_zero,zero_smul] using sep LocalSum.zero LocalSum.zero

theorem d (h : Rows F) (i : Fin 3) : Rows (fun z x => chart.d i (F z x)) := by
  induction h with
  | sep hf hg => simp only [d_scale]; exact sep hf (hg.d i)
  | add _ _ h k => simp only [map_add]; exact h.add k
  | scale s _ h => simp only [d_scale]; exact scale s h

theorem partials (h : Rows F) (w : Word) :
    Rows (fun z x => Contact.partials w (F z x)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.d i

theorem mul (h : Rows F) (k : Rows G) : Rows (fun z x => F z x * G z x) := by
  induction h with
  | sep a b =>
    induction k with
    | sep c d =>
      simpa only [smul_mul_assoc, mul_smul_comm, smul_smul,map_mul] using
        sep (c.mul a) (b.mul d)
    | add _ _ h k => simp only [mul_add]; exact h.add k
    | scale s _ h => simp only [mul_smul_comm]; exact scale s h
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | scale s _ h => simp only [smul_mul_assoc]; exact scale s h

theorem integrate (h : Rows F) :
    ∃ a : Q → R, LocalSum a ∧ ∀ z x, eval x (a z) = avg (F z x) := by
  induction h with
  | sep hf hg =>
    refine ⟨_,LocalSum.scale hg.mean hf,?_⟩
    intro z x
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | add _ _ h k =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,hf⟩ := k
    exact ⟨_,ha.add hb, fun z x => by rw [map_add,map_add,he,hf]⟩
  | scale s _ h =>
    obtain ⟨a,ha,he⟩ := h
    exact ⟨_,LocalSum.scale s ha,fun z x => by rw [map_smul,map_smul,he]⟩

theorem row (p : Poly L) (i j : J) :
    Rows (fun z x => region.mixedRow z p x i j) := by
  induction p with
  | lit | atom => exact zero
  | add _ _ h k => exact h.add k
  | mul a b h k =>
    exact ((scale (Scalar.val b) h).add (scale (Scalar.val a) k)).add
      ((sep (LocalSum.grad a i) (LocalSum.grad b j)).add
        (sep (LocalSum.grad b i) (LocalSum.grad a j)))

theorem integrate_squares (h : Rows F) (l : List Word) :
    ∃ a : Q → R, LocalSum a ∧ ∀ z x,
      eval x (a z) = (l.map fun w => avg ((Contact.partials w (F z x))^2)).sum := by
  induction l with
  | nil => exact ⟨_,LocalSum.zero,fun _ _ => by simp⟩
  | cons w l ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hb'⟩ := ((h.partials w).mul (h.partials w)).integrate
    refine ⟨_,hb.add ha,fun z x => ?_⟩
    rw [map_add,hb',he,List.map_cons,List.sum_cons,pow_two]

end Rows

/-- Integration of the squared regular row and its seven nonempty
mixed spatial partials in the second variable. -/
def rowMass (p : Poly L) (i j : J) : Q → R :=
  ((Rows.row p i j).integrate_squares words).choose

theorem local_rowMass (p : Poly L) (i j : J) : LocalSum (rowMass p i j) :=
  ((Rows.row p i j).integrate_squares words).choose_spec.1

theorem rowMass_eval (p : Poly L) (i j : J) (z : Q) (x : Point) :
    eval x (rowMass p i j z) = mass (region.mixedRow z p x i j) :=
  ((Rows.row p i j).integrate_squares words).choose_spec.2 z x

#print axioms rowMass_eval

#print axioms LocalSum.symbol
#print axioms Rows.row
#print axioms Rows.integrate
end ADM.Quantum.KernelTrace
