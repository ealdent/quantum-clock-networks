import SplitSystem
import SplitStencilPoisson

/-! # A classical symbol carried through operator products with variable Planck parameter -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {κ A τ : Type} [Ring A] [Algebra ℂ A]
  {l : Filter τ} {F : τ → Family (Addr n κ) A} {h : τ → ℝ}
  {p q : Config n κ → ℝ} {X Y : τ → A}

/-- Only the coefficients take limits here. The field variables are retained. -/
inductive Regular (l : Filter τ) (F : τ → Family (Addr n κ) A) :
    (Config n κ → ℝ) → (τ → A) → Prop where
  | scalar (r : ℝ) (z : τ → ℂ) (hz : Tendsto z l (𝓝 (r:ℂ))) :
      Regular l F (fun _ => r) (fun i => z i • (1:A))
  | field (a : Addr n κ) : Regular l F (fun x => x a) (fun i => (F i).φ a)
  | add {p q X Y} (e : Regular l F p X) (e' : Regular l F q Y) :
      Regular l F (fun x => p x + q x) (fun i => X i + Y i)
  | mul {p q X Y} (e : Regular l F p X) (e' : Regular l F q Y) :
      Regular l F (fun x => p x * q x) (fun i => X i * Y i)

theorem Regular.const (r : ℝ) : Regular l F (fun _ => r) (fun _ => (r:ℂ) • (1:A)) :=
  .scalar _ _ tendsto_const_nhds

theorem Regular.zero : Regular l F (fun _ => 0) (fun _ => (0:A)) := by
  simpa only [Complex.ofReal_zero,zero_smul] using (Regular.const (F:=F) (l:=l) 0)

theorem Regular.one : Regular l F (fun _ => 1) (fun _ => (1:A)) := by
  simpa only [Complex.ofReal_one,one_smul] using (Regular.const (F:=F) (l:=l) 1)

theorem Regular.smul (e : Regular l F p X) {r : ℝ} {z : τ → ℂ} (hz : Tendsto z l (𝓝 (r:ℂ))) :
    Regular l F (fun x => r * p x) (fun i => z i • X i) := by
  simpa only [smul_mul_assoc,one_mul] using (Regular.scalar _ _ hz).mul e

theorem Regular.neg (e : Regular l F p X) : Regular l F (fun x => -p x) (fun i => -X i) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_mul,one_mul]
    using e.smul (r:= -1) (z:=fun _ => ((-1:ℝ):ℂ)) tendsto_const_nhds

theorem Regular.sub (e : Regular l F p X) (e' : Regular l F q Y) :
    Regular l F (fun x => p x - q x) (fun i => X i - Y i) := by
  simpa only [sub_eq_add_neg] using e.add e'.neg

/-- The physical Planck parameter h divides each commutator. -/
def lie (h : τ → ℝ) (X Y : τ → A) (i : τ) : A :=
  ((h i:ℂ)⁻¹ * -Complex.I) • (X i * Y i - Y i * X i)

def Rule [DecidableEq κ] (h : τ → ℝ) (F : τ → Family (Addr n κ) A) :=
  ∀ a b, lie h (fun i => (F i).φ a) (fun i => (F i).φ b) =
      (fun _ => (symp n a b : ℂ) • (1:A))

def tree (h : τ → ℝ) (F : τ → Family (Addr n κ) A) :
    SplitLimit.Tree κ → τ → A
  | .leaf e => fun i => (grid n e).wick (F i)
  | .fork t u => lie h (tree h F t) (tree h F u)

#print axioms Regular.const
#print axioms Regular.zero
#print axioms Regular.one
#print axioms Regular.smul
#print axioms Regular.neg
#print axioms Regular.sub
#print axioms lie
#print axioms Rule
#print axioms tree

end ADM.Split.Semi
