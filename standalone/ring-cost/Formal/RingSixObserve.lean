import Formal.RingSixGeneric

/-!
One chosen local row sees every Gram column and every contracted
observation at its true order. Arbitrary bounded replacements, one or
many at a time, obey the corresponding upper bounds.
-/
noncomputable section
namespace RingSix
open Finset

abbrev Port (E I S : Type) := S → E → I
variable {E I S W : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype S]

def ray {k : Type} [CommSemiring k] (v : Local E I k) (x : Port E I S) := ∑ s, bundle v (x s)

def picked {k : Type} [CommSemiring k] (G : ArrayAt E I k) (r : Local E I k) : Local E I k :=
  fun i j => read (r i) (fun a => G i a j)

def atGram {k : Type} (G : ArrayAt E I k) (y : E → I) : Local E I k := fun i => G i (y i)
def answers {k : Type} [CommSemiring k] (G : ArrayAt E I k) (x : Port E I S) (y : E → I) :=
  ray (atGram G y) x

variable {G : ArrayAt E I K} {r : Local E I K}

omit [DecidableEq E] [DecidableEq I] [Fintype E] in
theorem boundedRows.pick (p : boundedRows r) (h : ∀ i j a, Bdd (G i j a)) :
    boundedRows (picked G r) :=
  fun i a => Bdd.sum (fun j _ => (p i j).mul (h i j a))

omit [DecidableEq E] [DecidableEq I] [Fintype I] in
theorem boundedRows.ray (p : boundedRows r) (x : Port E I S) : Bdd (RingSix.ray r x) :=
  Bdd.sum fun s _ => (sh_prod (f := fun i => r i (x s i)) (fun i _ => p i _)).1

omit [DecidableEq I] in
theorem chosen_ray (G : ArrayAt E I K) (r : Local E I K) (x : Port E I S) :
    ray (picked G r) x = traceOut (answers G x) r := by
  unfold traceOut answers ray
  simp only [bundle,picked,read,atGram,Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (E → I)))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.prod_sum (fun i j => r i j*G i j (x s i))]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.prod_mul_distrib,mul_comm]

omit [DecidableEq I] [Fintype S] in
theorem chosen_entry (G : ArrayAt E I K) (r : Local E I K) (i : E) (a : I) :
    traceOut (fun y => G i (y i) a) r =
      picked G r i a * ∏ p ∈ univ.erase i, ∑ j, r p j := by
  let f (p : E) (j : I) := r p j * if i = p then G i j a else 1
  have e : traceOut (fun y => G i (y i) a) r = ∏ p, ∑ j, f p j := by
    rw [Fintype.prod_sum f]
    apply sum_congr rfl
    intro y _
    simp only [f,bundle,prod_mul_distrib,Finset.prod_ite_eq,mem_univ,if_true]
    rw [mul_comm]
  rw [e,← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp [f,picked,read]
  apply prod_congr rfl
  intro p hp
  simp [f,(mem_erase.mp hp).1.symm]

structure Probe (G : ArrayAt E I K) (F : W → Port E I S) (r : Local E I K) : Prop where
  Gbdd : ∀ i j a, Bdd (G i j a)
  coeff : boundedRows r
  seen : ∀ i a j, G i j a ≼ₛ picked G r i a
  sees : ∀ w y, answers G (F w) y ≼ₛ ray (picked G r) (F w)

variable {F : W → Port E I S}

theorem choose_probe [Finite W] (h : ∀ i j a, Bdd (G i j a)) (F : W → Port E I S) :
    ∃ r, Probe G F r := by
  let T : W ⊕ E × I → (E → I) → K :=
    Sum.elim (fun w => answers G (F w)) (fun p y => G p.1 (y p.1) p.2)
  obtain ⟨r,b,d⟩ := generic T
  refine ⟨r,h,b,fun i a j => ?_,fun w y => ?_⟩
  · have k : G i j a ≼ₛ traceOut (fun y => G i (y i) a) r := d (.inr (i,a)) (fun _ => j)
    rw [chosen_entry] at k
    exact k.trans ((below_refl _).right (sh_prod (s := univ.erase i)
      (f := fun p => ∑ j, r p j) (fun p _ => Bdd.sum (fun j _ => b p j))).1)
  rw [chosen_ray]
  exact d (.inl w) y

namespace Probe
variable (p : Probe G F r) {e : K}
include p

omit [DecidableEq I] [DecidableEq E] in
theorem bounded : boundedRows (picked G r) := p.coeff.pick p.Gbdd

omit [DecidableEq I] in
theorem top (w) (t : Strong (mass (answers G (F w)))) : Strong (ray (picked G r) (F w)) := by
  have b (y) : boundedRows (atGram G y) := fun i j => p.Gbdd _ _ _
  obtain ⟨y,d⟩ := (strong_mass (v := answers G (F w)) (fun y => (b y).ray _)).mp t
  exact (p.sees w y).strong d (p.bounded.ray _)

omit [DecidableEq I] in
theorem same [Nonempty I] (w) (n : e ≠ 0) (t : mass (answers G (F w)) = mag e) :
    ray (picked G r) (F w) ≍ₛ e := by
  obtain ⟨a,y,c⟩ := mass_order n t
  apply Below.same _ (c.high.trans (p.sees w y))
  rw [chosen_ray]
  exact trace_bound a p.coeff

omit [DecidableEq I] in
theorem swap (w) {u : Local E I K} (b : boundedRows u) :
    ray (picked G u) (F w) ≼ₛ ray (picked G r) (F w) := by
  rw [chosen_ray]
  exact trace_bound (p.sees w) b

omit [DecidableEq I] [DecidableEq E] in
theorem change (i a) {u : I → K} (b : ∀ j, Bdd (u j)) :
    read u (fun j => G i j a) ≼ₛ picked G r i a :=
  Below.sum fun j _ => (p.seen i a j).left (b j)

end Probe

end RingSix
