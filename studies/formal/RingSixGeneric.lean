import Formal.RingSixFrame

/-!
Simultaneous scalar probes. At each site finitely many comparisons
exclude only finitely many complex constants. A single choice retains
the largest order of every prescribed multilinear observation.
-/
noncomputable section
namespace RingSix
open Finset

variable {E I W : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Finite W]

theorem preserve (x y : W → K) :
    ∃ z, Bdd z ∧ ∀ w, x w ≼ₛ x w + z*y w ∧ y w ≼ₛ x w + z*y w := by
  obtain ⟨c,h⟩ := (Set.finite_range (fun w => -sh (x w/y w))).exists_notMem
  let z := liftC c
  have b : Bdd z := lift_bdd _
  refine ⟨z,b,fun w => ?_⟩
  by_cases n : y w = 0
  · rw [n,mul_zero,add_zero]
    exact ⟨below_refl _,below_zero _⟩
  by_cases d : x w ≼ₛ y w
  · have e : Strong (x w/y w+z) := (d.div.add b).sh_ne.mp (by
      rw [sh_add d.div b,show sh z = c from (lim_const c).sh]
      intro f
      exact h ⟨w,(neg_eq_of_add_eq_zero_right f)⟩)
    have a : x w + z*y w ≍ₛ y w := by
      simpa [add_mul,div_mul_cancel₀ _ n] using (same_refl (y w)).left e
    exact ⟨d.trans a.high,a.high⟩
  have r := (below_total _ _).resolve_left d
  have s : ¬Strong (y w / x w) := fun t => d (below_of_div (by rw [← inv_div]; exact t.inv.bdd) n)
  have d := r
  have e := strong_one.add (b.mul_tiny (d.div.cases.resolve_right s))
  have a : x w + z*y w ≍ₛ x w := by
    simpa only [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (d.nz n)] using (same_refl (x w)).left e
  exact ⟨a.high,d.trans a.high⟩

theorem linear_probe (f : W → I → K) :
    ∃ z : I → K, (∀ j, Bdd (z j)) ∧ ∀ w j, f w j ≼ₛ read z (f w) := by
  suffices ∀ s : Finset I, ∃ z : I → K, (∀ j, Bdd (z j)) ∧
      ∀ w j, j ∈ s → f w j ≼ₛ read z (f w) by
    obtain ⟨z,b,h⟩ := this univ
    exact ⟨z,b,fun w j => h w j (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => bdd_zero,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨z,b,h⟩ := ih
    obtain ⟨c,d,p⟩ := preserve (fun w => read z (f w)) (fun w => f w a)
    refine ⟨fun j => z j + if a = j then c else 0,fun j => (b j).add
      (by split; exact d; exact bdd_zero),fun w j hj => ?_⟩
    rw [show read (fun j => z j + if a = j then c else 0) (f w) =
        read z (f w) + c*f w a by simp [read,add_mul,ite_mul,sum_add_distrib]]
    rcases mem_insert.mp hj with rfl|k
    · exact (p w).2
    · exact (h w j k).trans (p w).1

def boundedRows (r : Local E I K) := ∀ i j, Bdd (r i j)
def atRow (y : E → I) : Local E I K := fun i j => if y i = j then 1 else 0
def traceOut (f : (E → I) → K) (r : Local E I K) := ∑ y, f y * bundle r y

omit [DecidableEq E] [Fintype E] [Fintype I] in
theorem atRow_bdd (y : E → I) : boundedRows (atRow y) := by
  intro i j; unfold atRow; split; exact bdd_one; exact bdd_zero

theorem trace_basis (f : (E → I) → K) (y : E → I) : traceOut f (atRow y) = f y := by
  classical
  simp only [traceOut,bundle,atRow,prod_boole,mem_univ,forall_const,← funext_iff,mul_ite,mul_one,mul_zero,
    sum_ite_eq,if_true]

omit [DecidableEq I] in
theorem trace_bound {f : (E → I) → K} {r : Local E I K} {e : K}
    (h : ∀ y, f y ≼ₛ e) (b : boundedRows r) : traceOut f r ≼ₛ e :=
  Below.sum fun y _ => (h y).right (sh_prod (f := fun i => r i (y i)) (fun i _ => b i _)).1

theorem trace_update (f : (E → I) → K) (r : Local E I K) (i : E) :
    ∃ a : I → K, ∀ z, traceOut f (Function.update r i z) = read z a := by
  let g (y : E → I) := f y * ∏ k ∈ univ.erase i, r k (y k)
  refine ⟨fun j => ∑ y, if y i = j then g y else 0,fun z => ?_⟩
  unfold read
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have h : ∏ k ∈ univ.erase i, Function.update r i z k (y k) =
      ∏ k ∈ univ.erase i, r k (y k) := by
    apply prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [bundle,← mul_prod_erase _ _ (mem_univ i),h,Function.update_self]
  simp [mul_ite,g]
  ring

def combine (s : Finset E) (r : Local E I K) (y : E → I) : Local E I K :=
  fun i => if i ∈ s then r i else atRow y i

theorem generic (F : W → (E → I) → K) :
    ∃ r : Local E I K, boundedRows r ∧ ∀ w y, F w y ≼ₛ traceOut (F w) r := by
  suffices ∀ s : Finset E, ∃ r : Local E I K, boundedRows r ∧
      ∀ w y, F w y ≼ₛ traceOut (F w) (combine s r y) by
    obtain ⟨r,b,h⟩ := this univ
    have c (y) : combine univ r y = r := by funext i; simp [combine]
    exact ⟨r,b,by simpa [c] using h⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have c (y) : combine ∅ (0 : Local E I K) y = atRow y := by funext i; simp [combine]
    exact ⟨0,fun _ _ => bdd_zero,by simpa [c,trace_basis] using fun w y => below_refl (F w y)⟩
  | @insert i s _ ih =>
    obtain ⟨r,b,h⟩ := ih
    choose a u using fun p : W × (E → I) => trace_update (F p.1) (combine s r p.2) i
    obtain ⟨z,t,g⟩ := linear_probe a
    refine ⟨Function.update r i z,?_,fun w y => ?_⟩
    · intro k j
      by_cases e : k = i
      · subst k; rw [Function.update_self]; exact t _
      rw [Function.update_of_ne e]; exact b _ _
    have c : combine (insert i s) (Function.update r i z) y =
        Function.update (combine s r y) i z := by
      funext k
      by_cases e : k = i
      · subst k; simp [combine]
      simp [combine,e]
    have base := u (w,y) (combine s r y i)
    rw [Function.update_eq_self] at base
    have l := u (w,y) z
    rw [c,l]
    apply (h w y).trans
    rw [base]
    apply Below.sum
    intro j _
    apply (g (w,y) j).left
    unfold combine
    split
    · exact b _ _
    · exact atRow_bdd y _ _

end RingSix
