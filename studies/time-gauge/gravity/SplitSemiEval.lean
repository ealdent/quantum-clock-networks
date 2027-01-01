import SplitSemiEvalMap
import SplitCap

/-! # Fixed products in the occupation Hilbert space at vanishing parameter -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Moment (CellPoly)

variable {n : ℕ} {κ τ : Type} {l : Filter τ}
  {x : τ → Config n κ} {q : Config n κ} {d : τ → ℝ}
  {p r : Config n κ → ℝ}

/-- Ordered products need regularity only for the entries of the fixed list. -/
theorem regular_product {A : Type} [Ring A] [Algebra ℂ A]
    {F : τ → Family (Addr n κ) A} {ι : Type*}
    {P : ι → Config n κ → ℝ} {U : ι → τ → A}
    (w : List ι) (h : ∀ a ∈ w, Regular l F (P a) (U a)) :
    Regular l F (fun z => (w.map fun a => P a z).prod) (fun i => (w.map fun a => U a i).prod) := by
  induction w with
  | nil => exact Regular.one
  | cons a w ih =>
    simpa only [List.map_cons,List.prod_cons] using
      (h a List.mem_cons_self).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Regular.eval_embed {F : τ → Family (Addr n κ) (Module.End ℂ CellPoly)}
    {G : Addr n κ → Module.End ℂ CellPoly} {X : τ → Module.End ℂ CellPoly}
    (e : Regular l F p X)
    (hF : ∀ i a, (F i).φ a = (x i a:ℂ) • (1 : Module.End ℂ CellPoly) + (d i:ℂ) • G a)
    (hx : Tendsto x l (𝓝 q)) (hd : Tendsto d l (𝓝 0)) (v : CellPoly) :
    Tendsto (fun i => Finite.embed (X i v)) l (𝓝 ((p q:ℂ) • Finite.embed v)) :=
  e.eval_map hF hx hd Finite.embed v

variable {β γ : Type} {F : τ → Family (Addr n κ) (Grid.Op β γ)}
  {G : Addr n κ → Grid.Op β γ} {X Y : τ → Grid.Op β γ}

/-- Joint matrix elements with an arbitrary regular product on each side. -/
theorem Regular.eval_gram (e : Regular l F p X) (e' : Regular l F r Y)
    (hF : ∀ i a, (F i).φ a = (x i a:ℂ) • (1 : Grid.Op β γ) + (d i:ℂ) • G a)
    (hx : Tendsto x l (𝓝 q)) (hd : Tendsto d l (𝓝 0)) (u v : Grid.Poly β γ) :
    Tendsto (fun i => Grid.gram (X i u) (Y i v)) l
      (𝓝 ((p q:ℂ) * (r q:ℂ) * Grid.gram u v)) := by
  have h := (e.eval_map hF hx hd (Realization.J β γ) u).inner (𝕜:=ℂ)
    (e'.eval_map hF hx hd (Realization.J β γ) v)
  rw [mul_comm (p q:ℂ) (r q:ℂ)]
  simpa only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Realization.J_inner,mul_assoc]
    using h

/-- After subtracting the classical symbols all these pairings vanish. -/
theorem Regular.eval_covariance (e : Regular l F p X) (e' : Regular l F r Y)
    (hF : ∀ i a, (F i).φ a = (x i a:ℂ) • (1 : Grid.Op β γ) + (d i:ℂ) • G a)
    (hx : Tendsto x l (𝓝 q)) (hd : Tendsto d l (𝓝 0)) (u v : Grid.Poly β γ) :
    Tendsto (fun i => Grid.gram (X i u - (p q:ℂ) • u) (Y i v - (r q:ℂ) • v)) l (𝓝 0) := by
  have h := (e.sub (Regular.const (p q))).eval_gram (e'.sub (Regular.const (r q))) hF hx hd u v
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    sub_self,Complex.ofReal_zero,zero_mul] using h

#print axioms regular_product
#print axioms Regular.eval_embed
#print axioms Regular.eval_gram
#print axioms Regular.eval_covariance
end ADM.Split.Semi
