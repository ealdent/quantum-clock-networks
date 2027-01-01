import WeightDomain
import WeightRestriction

/-! # Generation by repeated multiplication on the unit -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 190000

def start (G : L → Prop) : domain G := ⟨seed,seed_mem G⟩
variable {G : L → Prop} {a b : L}

def insert (ha : G a) : Module.End ℂ (domain G) :=
  (mult a).restrict (p := domain G) (fun _ hp => mult_mem ha hp)

theorem insert_val (ha : G a) (p : domain G) : (insert ha p).val = mult a p.val := rfl

theorem insert_start (ha : G a) : insert ha (start G) = ⟨atom a,atom_mem ha⟩ :=
  Subtype.ext (mult_seed a)

theorem insert_comm (ha : G a) (hb : G b) (p : domain G) :
    insert ha (insert hb p) = insert hb (insert ha p) :=
  Subtype.ext (LinearMap.congr_fun (mult_comm a b) p.val)

theorem induction (P : ↥(domain G) → Prop) (hs : P (start G))
    (ha : ∀ p q, P p → P q → P (p+q))
    (hc : ∀ c : ℂ, ∀ p, P p → P (c • p))
    (hm : ∀ a (h : G a) p, P p → P (insert h p)) (w : domain G) : P w := by
  have gen (a : Poly L) (h : Poly.Uses G a) :
      ∀ p : domain G, P p → ∃ q : domain G, P q ∧
        ∀ z, q.val.val z = (Poly.ev (region.calculus.value z) a:ℂ) * p.val.val z := by
    induction a with
    | lit r => exact fun p hp => ⟨_,hc r p hp,fun _ => rfl⟩
    | atom b => exact fun p hp => ⟨_,hm b h p hp,fun _ => mult_apply _ _ _⟩
    | add a b ia ib =>
      intro p hp
      obtain ⟨x,hx,ex⟩ := ia h.1 p hp
      obtain ⟨y,hy,ey⟩ := ib h.2 p hp
      refine ⟨_,ha x y hx hy,fun z => ?_⟩
      rw [Submodule.coe_add,Submodule.coe_add,Pi.add_apply,ex,ey,Poly.ev_add,
        Complex.ofReal_add,add_mul]
    | mul a b ia ib =>
      intro p hp
      obtain ⟨y,hy,ey⟩ := ib h.2 p hp
      obtain ⟨x,hx,ex⟩ := ia h.1 y hy
      refine ⟨_,hx,fun z => ?_⟩
      rw [ex,ey,Poly.ev_mul,Complex.ofReal_mul,mul_assoc]
  obtain ⟨a,b,ea,eb,eq⟩ := mem_domain.mp w.property
  obtain ⟨x,hx,ex⟩ := gen a ea (start G) hs
  obtain ⟨y,hy,ey⟩ := gen b eb (start G) hs
  have e : w = x + Complex.I • y := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    rw [eq,Submodule.coe_add,Submodule.coe_add,Pi.add_apply,
      Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Pi.smul_apply,ex,ey,
      start,seed_apply,mul_one,mul_one]
    rfl
  rw [e]
  exact ha _ _ hx (hc _ _ hy)

variable {r : L → ℝ}
theorem eval_insert (e : Consistent G r) (ha : G a) (p : domain G) :
    evalAt e (insert ha p) = (r a : ℂ) * evalAt e p := evalAt_mult e ha p.property

#print axioms insert_start
#print axioms insert_comm
#print axioms induction
#print axioms eval_insert
end ADM.Quantum.Weight
