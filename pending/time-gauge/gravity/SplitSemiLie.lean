import SplitSemiWick
import SplitSemiClass

/-! # Correspondence for arbitrary Lie words before removing the spatial cutoff -/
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

theorem Regular.smooth (e : Regular l F p X) : Smooth p := by
  induction e with
  | scalar r => exact Smooth.const r
  | field a => exact Smooth.letter a
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem lie_sum (h : τ → ℝ) (X Y Z : τ → A) :
    lie h (X+Y) Z = lie h X Z + lie h Y Z := by
  funext i
  simp only [lie,Pi.add_apply,add_mul,mul_add,smul_sub,smul_add]
  abel

theorem lie_product (h : τ → ℝ) (X Y Z : τ → A) :
    lie h (X*Y) Z = X * lie h Y Z + lie h X Z * Y := by
  funext i
  simp only [lie,Pi.add_apply,Pi.mul_apply,smul_mul_assoc,mul_smul_comm,
    mul_sub,sub_mul,mul_assoc,smul_sub]
  abel

theorem lie_rev (h : τ → ℝ) (X Y : τ → A) : lie h X Y = -lie h Y X := by
  funext i
  rw [lie,Pi.neg_apply,lie,←smul_neg,neg_sub]

variable [DecidableEq κ] [Fintype κ]

theorem central (h : τ → ℝ) (z : τ → ℂ) (r : ℝ) :
    Regular l F (poisson (fun _ => r) q) (lie h (fun i => z i • (1:A)) Y) := by
  have he : lie h (fun i => z i • (1:A)) Y = (fun _ => (0:A)) := by
    funext i
    simp [lie]
  rw [he,poisson_const_left]
  exact .zero

theorem Regular.against (e : Regular l F p X) (law : Rule h F) (b : Addr n κ) :
    Regular l F (poisson p (fun x => x b)) (lie h X (fun i => (F i).φ b)) := by
  induction e with
  | scalar r z => exact central h z r
  | field a =>
    rw [law a b,poisson_letter]
    exact .const _
  | @add u v M N a b hu hv =>
    change Regular l F (poisson (u+v) _) (lie h (M+N) _)
    rw [lie_sum,poisson_add_left a.smooth b.smooth]
    exact hu.add hv
  | @mul u v M N a b hu hv =>
    change Regular l F (poisson (u*v) _) (lie h (M*N) _)
    rw [lie_product,poisson_mul_left a.smooth b.smooth]
    exact (a.mul hv).add (hu.mul b)

theorem Regular.bracket (e : Regular l F p X) (e' : Regular l F q Y) (law : Rule h F) :
    Regular l F (poisson p q) (lie h X Y) := by
  induction e with
  | scalar r z => exact central h z r
  | field a =>
    rw [lie_rev,poisson_skew]
    exact (e'.against law a).neg
  | @add u v M N a b hu hv =>
    change Regular l F (poisson (u+v) _) (lie h (M+N) _)
    rw [lie_sum,poisson_add_left a.smooth b.smooth]
    exact hu.add hv
  | @mul u v M N a b hu hv =>
    change Regular l F (poisson (u*v) _) (lie h (M*N) _)
    rw [lie_product,poisson_mul_left a.smooth b.smooth]
    exact (a.mul hv).add (hu.mul b)

/-- Arbitrary finite Lie trees, with no Wick exactness assumption. -/
theorem correspondence (hc : ∀ a b, Tendsto (fun i => (F i).C a b) l (𝓝 0))
    (law : Rule h F) (t : SplitLimit.Tree κ) :
    Regular l F (t.grid n) (tree h F t) := by
  induction t with
  | leaf e =>
    rw [tree,SplitLimit.Tree.grid,←eval_grid]
    exact regular_wick hc _
  | fork a b ha hb => exact ha.bracket hb law

#print axioms Regular.smooth
#print axioms lie_sum
#print axioms lie_product
#print axioms lie_rev
#print axioms central
#print axioms Regular.against
#print axioms Regular.bracket
#print axioms correspondence

end ADM.Split.Semi
