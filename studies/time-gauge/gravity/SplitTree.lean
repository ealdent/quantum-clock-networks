import SplitForm

/-! # A common quantum cutoff for exact commutator trees -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter TorusSpace
namespace W
open SplitWick.Wave.Cube (Frequency side scale frame)
variable {κ : Type} [DecidableEq κ] [Fintype κ]

def bound : SplitLimit.Tree κ → ℕ
  | .leaf e => degree e
  | .fork x y => bound x + bound y - 2

def model (n : ℕ) : SplitLimit.Tree κ → Chart n κ
  | .leaf e => grid n e
  | .fork x y => bracket (symp n) (model n x) (model n y)

omit [Fintype κ] in
theorem degrees (n : ℕ) (t : SplitLimit.Tree κ) : (model n t).Degree (bound t) := by
  induction t with
  | leaf e => exact degree_grid n e
  | fork _ _ hx hy => exact deg_bracket (symp n) hx hy

theorem classical (n : ℕ) (t : SplitLimit.Tree κ) : (model n t).eval = t.grid n := by
  induction t with
  | leaf e => exact eval_grid n e
  | fork x y hx hy => rw [model,eval_bracket,hx,hy,Tree.grid]

/-- A Lie word made of actual compositions of the same cutoff operators.
Each bracket includes the Dirac factor 1/i. -/
def quantum (j : ℕ) : SplitLimit.Tree κ → Grid.Op Frequency κ
  | .leaf e => action e j
  | .fork x y => (-Complex.I) • (quantum j x * quantum j y - quantum j y * quantum j x)

def Safe : SplitLimit.Tree κ → Prop
  | .leaf _ => True
  | .fork x y => Safe x ∧ Safe y ∧ ∀ j, Exact (system (index j) κ)
      (model (index j) x) (model (index j) y)

variable {x y t : SplitLimit.Tree κ}

omit [Fintype κ] in
theorem Safe.eqn (h : Safe t) (j : ℕ) :
    quantum j t = (model (index j) t).wick (system (index j) κ) := by
  induction t with
  | leaf e => rfl
  | fork x y hx hy =>
    obtain ⟨hl,hr,hp⟩ := h
    rw [quantum,hx hl,hy hr,(hp j).result (quantum_law _ _),smul_smul,neg_mul,
      Complex.I_mul_I,neg_neg,one_smul,model]

omit [Fintype κ] in
theorem Safe.flip (h : Safe (.fork x y)) : Safe (.fork y x) :=
  ⟨h.2.1,h.1,fun j => (h.2.2 j).symm⟩

theorem Safe.limit (h : Safe t) {e : Form κ} (he : t.continuum = target e) :
    Wave.Converges (fun j => quantum j t) (form e) := by
  have lim (q : κ × Bool → R) := t.limit q
  simp only [he, ←classical] at lim
  obtain ⟨A,hA,ha⟩ := matrix (fun n => model n t) _ (fun n => degrees n t) lim
  rw [← hA.unique (encodes e)]
  simp only [h.eqn]
  exact ha

theorem Safe.inside (h : Safe t) : Wave.Converges (fun j => quantum j t) (form t.expansion) :=
  h.limit t.continuum_expansion

theorem Safe.compare {s : SplitLimit.Tree κ} (h : Safe t) (g : Safe s) (he : t.continuum = s.continuum)
    (u v : Grid.Poly Frequency κ) :
    Tendsto (fun j => Grid.gram u (quantum j t v) - Grid.gram u (quantum j s v))
      atTop (𝓝 0) := by
  simpa only [sub_self] using (h.limit (e:=s.expansion)
    (he.trans s.continuum_expansion) u v).sub (g.inside u v)

end W

#print axioms W.degrees
#print axioms W.classical
#print axioms W.Safe.eqn
#print axioms W.Safe.flip
#print axioms W.Safe.limit
#print axioms W.Safe.inside
#print axioms W.Safe.compare

end ADM.Split
