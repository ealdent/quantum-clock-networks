import DistinctPoints
import Mathlib.Analysis.Complex.Basic

/-! Operators on complex-valued functions, with all presentations of
one function identified. The configuration space is arbitrary. -/
noncomputable section
namespace Wheeler
open Poly
variable {Q L : Type}

namespace Domain
variable (x : Q → L → ℝ)

def amp (a b : Poly L) (q : Q) := (ev (x q) a : ℂ) + Complex.I * ev (x q) b

theorem amp_inj {a b c d : Poly L} (h : amp x a b = amp x c d) :
    (∀ q, ev (x q) a = ev (x q) c) ∧ (∀ q, ev (x q) b = ev (x q) d) := by
  constructor
  · intro q
    simpa [amp] using congrArg Complex.re (congrFun h q)
  · intro q
    simpa [amp] using congrArg Complex.im (congrFun h q)

theorem amp_add (a b c d : Poly L) :
    amp x (add a c) (add b d) = amp x a b + amp x c d := by
  ext q
  all_goals simp [amp]; ring

def scale1 (z : ℂ) (a b : Poly L) : Poly L := add (mul (lit z.re) a) (mul (lit (-z.im)) b)
def scale2 (z : ℂ) (a b : Poly L) : Poly L := add (mul (lit z.im) a) (mul (lit z.re) b)

theorem amp_scale (z : ℂ) (a b : Poly L) :
    amp x (scale1 z a b) (scale2 z a b) = z • amp x a b := by
  funext q
  apply Complex.ext <;> simp [amp, scale1, scale2, Complex.mul_re, Complex.mul_im] <;> ring

def space : Submodule ℂ (Q → ℂ) where
  carrier := {f | ∃ a b, amp x a b = f}
  zero_mem' := ⟨lit 0, lit 0, funext fun q => by simp [amp]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,amp_add x a b c d⟩
  smul_mem' := by
    rintro z _ ⟨a,b,rfl⟩
    exact ⟨_,_,amp_scale x z a b⟩

abbrev Wave := ↥(space x)
def wave (a b : Poly L) : Wave x := ⟨amp x a b,a,b,rfl⟩
theorem cases (p : Wave x) : ∃ a b, p = wave x a b := by
  obtain ⟨a,b,h⟩ := p.property
  exact ⟨a,b,Subtype.ext h.symm⟩

/-- A linear rule on expressions that respects equality as functions. -/
structure Preserves (D : Poly L → Poly L) : Prop where
  eq : ∀ {a b}, (∀ q, ev (x q) a = ev (x q) b) → ∀ q, ev (x q) (D a) = ev (x q) (D b)
  add : ∀ a b q, ev (x q) (D (add a b)) = ev (x q) (D a) + ev (x q) (D b)
  smul : ∀ c a q, ev (x q) (D (mul (lit c) a)) = c * ev (x q) (D a)

variable {x} {D : Poly L → Poly L}
namespace Preserves
variable (h : Preserves x D)
include h

theorem existsUnique (p : Wave x) :
    ∃! y : Wave x, ∀ a b, p = wave x a b → y = wave x (D a) (D b) := by
  obtain ⟨a,b,rfl⟩ := cases x p
  refine ⟨wave x (D a) (D b), ?_, fun y hy => hy _ _ rfl⟩
  intro c d h'
  have eq := amp_inj x (congrArg Subtype.val h')
  apply Subtype.ext
  funext q
  exact congrArg₂ (fun r s : ℝ => (r:ℂ) + Complex.I * s) (h.eq eq.1 q) (h.eq eq.2 q)


def apply (p : Wave x) : Wave x := (h.existsUnique p).exists.choose

theorem apply_wave (a b : Poly L) : h.apply (wave x a b) = wave x (D a) (D b) :=
  (h.existsUnique _).exists.choose_spec a b rfl

def op : Module.End ℂ (Wave x) where
  toFun := h.apply
  map_add' p r := by
    obtain ⟨a,b,rfl⟩ := cases x p
    obtain ⟨c,d,rfl⟩ := cases x r
    rw [show wave x a b + wave x c d = wave x (Poly.add a c) (Poly.add b d) from
      Subtype.ext (amp_add x a b c d).symm, apply_wave, apply_wave, apply_wave]
    apply Subtype.ext
    change amp x _ _ = amp x _ _ + amp x _ _
    rw [← amp_add]
    funext q
    simp only [amp, h.add, ev_add]
  map_smul' z p := by
    obtain ⟨a,b,rfl⟩ := cases x p
    rw [show z • wave x a b = wave x (scale1 z a b) (scale2 z a b) from
      Subtype.ext (amp_scale x z a b).symm, apply_wave, apply_wave]
    apply Subtype.ext
    change amp x _ _ = z • amp x (D a) (D b)
    rw [← amp_scale]
    funext q
    simp only [amp, scale1, scale2, h.add, h.smul, ev_add, ev_mul, ev_lit]

@[simp] theorem op_wave (a b : Poly L) : h.op (wave x a b) = wave x (D a) (D b) :=
  h.apply_wave a b

end Preserves
end Domain

namespace Calculus
variable {V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  {C : Calculus Q L V P}

theorem preserve_delta {u : L → L} (hu : ∀ q, ∃ v, ∀ a,
    C.value q (u a) = C.pair (C.momentum q a) v) :
    Domain.Preserves C.value (delta u) where
  eq h q := by
    obtain ⟨v,hv⟩ := hu q
    rw [C.delta_value q u v hv, C.delta_value q u v hv, C.grad_eq h]
  add := fun _ _ _ => rfl
  smul := by intros; simp

theorem Locality.preserve_H (h : C.Locality) {N : L → L → L} (U : L)
    (hn : ∀ q, ∃ A, C.SymbolAt q N A) :
    Domain.Preserves C.value (H N U) where
  eq he q := by
    obtain ⟨A,g⟩ := hn q
    have hk := h.kin_eq he g
    unfold val at hk
    simp only [H, ev_add, ev_mul, hk, he q]
  add := by intros; simp [H]; ring
  smul := by intros; simp [H]; ring

#print axioms Domain.Preserves.op_wave
#print axioms preserve_delta
#print axioms Locality.preserve_H
end Calculus
end Wheeler
