import Formal.RingSixPlane

/-!
Take ordinary complex limits of bounded arrays along the chosen
ultrafilter. Only bounded entries are used in the algebraic identities.
-/
noncomputable section
namespace RingSix
open Filter

open Classical in
def sh (x : K) : ℂ := if h : Bdd x then h.choose else 0

def liftC (x : ℂ) : K := Germ.const x
def sv (x : V K) : V ℂ := fun i => sh (x i)
def sm (A : M K) : M ℂ := fun i => sv (A i)
def lv (x : V ℂ) : V K := fun i => liftC (x i)
def lm (A : M ℂ) : M K := fun i => lv (A i)

variable {x y : K} {a : ℂ} {u v : V K} {A B : M K}

theorem Bdd.lim (p : Bdd x) : Lim x (sh x) := by rw [sh,dif_pos p]; exact p.choose_spec
theorem Lim.sh (p : Lim x a) : RingSix.sh x = a := p.bdd.lim.unique p
theorem Tiny.sh (p : Tiny x) : RingSix.sh x = 0 := Lim.sh p
theorem Strong.sh (p : Strong x) : RingSix.sh x ≠ 0 := by
  obtain ⟨a,h,n⟩ := p
  rwa [h.sh]
theorem Bdd.sh_zero (p : Bdd x) : sh x = 0 ↔ Tiny x :=
  ⟨fun h => (show Lim x 0 by rw [← h]; exact p.lim),Tiny.sh⟩
theorem Bdd.sh_ne (p : Bdd x) : sh x ≠ 0 ↔ Strong x :=
  ⟨p.lim.strong,Strong.sh⟩

@[simp] theorem sh_zero : sh 0 = 0 := lim_zero.sh
@[simp] theorem sh_one : sh 1 = 1 := lim_one.sh
theorem sh_add (p : Bdd x) (q : Bdd y) : sh (x+y) = sh x + sh y := (p.lim.add q.lim).sh
theorem sh_sub (p : Bdd x) (q : Bdd y) : sh (x-y) = sh x - sh y := (p.lim.sub q.lim).sh
theorem sh_mul (p : Bdd x) (q : Bdd y) : sh (x*y) = sh x * sh y := (p.lim.mul q.lim).sh
theorem sh_div (p : Bdd x) (q : Strong y) : sh (x/y) = sh x / sh y :=
  (p.lim.div q.bdd.lim q.sh).sh
theorem sh_neg (p : Bdd x) : sh (-x) = -sh x := by simpa using sh_sub bdd_zero p

theorem lift_bdd (x : ℂ) : Bdd (liftC x) := (lim_const _).bdd
theorem lv_bdd (v : V ℂ) : VB (lv v) := fun _ => lift_bdd _
theorem lm_bdd (B : M ℂ) : MB (lm B) := fun _ => lv_bdd _
@[simp] theorem sh_lift (x : ℂ) : sh (liftC x) = x := (lim_const _).sh
@[simp] theorem sv_lv (v : V ℂ) : sv (lv v) = v := by ext i; simp [sv,lv]
@[simp] theorem sm_lm (A : M ℂ) : sm (lm A) = A := by funext i; exact sv_lv _
theorem sh_dot (p : VB u) (q : VB v) : sh (dot u v) = dot (sv u) (sv v) := by
  rw [dot,sh_add ((p 0).mul (q 0)) ((p 1).mul (q 1)),sh_mul (p _) (q _),sh_mul (p _) (q _)]
  rfl
theorem sh_wedge (p : VB u) (q : VB v) : sh (wedge u v) = wedge (sv u) (sv v) := by
  rw [wedge,sh_sub ((p 0).mul (q 1)) ((p 1).mul (q 0)),sh_mul (p _) (q _),sh_mul (p _) (q _)]
  rfl
theorem sh_act (p : MB A) (q : VB v) : sv (act A v) = act (sm A) (sv v) :=
  funext fun i => sh_dot (p i) q
theorem sh_det (p : MB A) : sh (det A) = det (sm A) := sh_wedge (p 0) (p 1)
theorem sh_mm (p : MB A) (q : MB B) : sm (mm A B) = mm (sm A) (sm B) :=
  funext fun i => sh_act q.trn (p i)
theorem Alive.sv_ne (p : Alive v) : sv v ≠ 0 := by
  obtain ⟨i,h⟩ := p
  exact fun e => h.sh (congrFun e i)

theorem sh_sum {I : Type*} {s : Finset I} {f : I → K} (h : ∀ i ∈ s, Bdd (f i)) :
    sh (∑ i ∈ s, f i) = ∑ i ∈ s, sh (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have b := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,sh_add (h a (Finset.mem_insert_self _ _))
      (Bdd.sum b),ih b]

theorem sh_prod {I : Type*} {s : Finset I} {f : I → K} (h : ∀ i ∈ s, Bdd (f i)) :
    Bdd (∏ i ∈ s, f i) ∧ sh (∏ i ∈ s, f i) = ∏ i ∈ s, sh (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdd_one]
  | @insert a s ha ih =>
    obtain ⟨b,c⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have y := h a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,sh_mul y b,c]
    exact ⟨y.mul b,rfl⟩

/-- Normalize a nonzero three-term dependence. -/
theorem normal_three (u v w : V K) :
    ∃ a b c : K, Bdd a ∧ Bdd b ∧ Bdd c ∧ (Strong a ∨ Strong b ∨ Strong c) ∧
      ∀ i, a*u i + b*v i = c*w i := by
  obtain ⟨a,b,c,r,d⟩ := three_vectors u v w
  let f : Fin 3 → K := ![a,b,c]
  obtain ⟨i,h⟩ := scale_pick f
  have n : f i ≠ 0 := by
    rcases r with q|q|q
    · exact (h 0).nz q
    · exact (h 1).nz q
    · exact (h 2).nz q
  refine ⟨a / f i,b / f i,c / f i,(h 0).div,(h 1).div,(h 2).div,?_,?_⟩
  · have p : Strong (f i / f i) := by rw [div_self n]; exact strong_one
    fin_cases i
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr p)
  intro j
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,d]

end RingSix
