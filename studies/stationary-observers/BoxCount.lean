import Std
/-!
The alphabet L is a duplicate-free exhaustive list. A word of n+1
letters is a first letter and a word of n letters. A regular relation
has q possible first letters for every occupied tail, recursively in
every first-letter section. This tests all single-site fibers.
-/
namespace BoxCount

noncomputable section
open Classical
variable {A : Type}

def total (f : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => f x + total f xs

def cnt (L : List A) (P : A → Prop) : Nat :=
  total (fun x => if P x then 1 else 0) L

theorem mono {P Q : A → Prop} (L : List A) (h : ∀ x, P x → Q x) :
    cnt L P ≤ cnt L Q := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold cnt at *
    rw [total,total]
    have hx := h x
    split <;> grind

theorem strict {P Q : A → Prop} (L : List A) (h : ∀ x, P x → Q x)
    {a : A} (ha : a ∈ L) (ea : ¬ P a) (qa : Q a) :
    cnt L P < cnt L Q := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    have weak := mono xs h
    rcases List.mem_cons.mp ha with e|e
    · subst x
      unfold cnt at *
      rw [total,total, if_neg ea,if_pos qa]
      omega
    · have lt := ih e
      have hx := h x
      unfold cnt at *
      rw [total,total]
      split <;> grind

theorem filter_count (L : List A) (P : A → Prop) :
    (L.filter fun x => decide (P x)).length = cnt L P := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold cnt at *
    by_cases h : P x <;> simp [total,h,ih,Nat.add_comm]

theorem complement (L : List A) (P : A → Prop) :
    cnt L P + cnt L (fun a => ¬ P a) = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    unfold cnt at *
    rw [total,total,List.length_cons]
    split <;> grind

theorem empty (L : List A) (P : A → Prop) (h : ∀ x ∈ L, ¬ P x) :
    cnt L P = 0 := by
  rw [← filter_count]
  have e : (L.filter fun x => decide (P x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [h a ha]
  rw [e]
  rfl

theorem miss (L : List A) (cover : ∀ a, a ∈ L) (P : A → Prop)
    (h : cnt L P + 1 = L.length) :
    ∃ a, ∀ z, P z ↔ z ≠ a := by
  have s := complement L P
  have t : cnt L (fun a => ¬ P a) = 1 := by omega
  rw [← filter_count,List.length_eq_one_iff] at t
  obtain ⟨a,ha⟩ := t
  refine ⟨a,fun z => ?_⟩
  have e := List.mem_filter (p := fun x => @decide (¬ P x) (Classical.propDecidable _)) (x := z) (as := L)
  rw [ha] at e
  simp [cover] at e
  grind

theorem one_letter (L : List A) (nd : L.Nodup) (a : A) (ha : a ∈ L) :
    cnt L (fun x => x = a) = 1 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with e|e
    · subst x
      have w := empty xs (fun x => x = a) (fun x hx eq => hn (eq ▸ hx))
      unfold cnt at *
      simp [total,w]
    · have hne : x ≠ a := fun eq => hn (eq.symm ▸ e)
      have w := ih ht e
      unfold cnt at *
      simp [total,w,hne]

theorem weighted_lower (L : List A) (P : A → Prop) (f : A → Nat) (n : Nat)
    (h : ∀ a, P a → n ≤ f a) : cnt L P * n ≤ total f L := by
  induction L with
  | nil => simp [total,cnt]
  | cons x xs ih =>
    unfold cnt at *
    have hx := h x
    rw [total,total,Nat.add_mul]
    split <;> simp <;> grind

theorem weighted_exact (L : List A) (P : A → Prop) (f : A → Nat) (n : Nat)
    (h : ∀ a, f a = if P a then n else 0) : total f L = cnt L P * n := by
  induction L with
  | nil => simp [total,cnt]
  | cons x xs ih =>
    unfold cnt at *
    rw [total,total,Nat.add_mul,ih,h x]
    split <;> simp

def Word (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => A × Word A n

abbrev Reln (A : Type) (n : Nat) := Word A n → Prop

def count (L : List A) : (n : Nat) → Reln A n → Nat
  | 0, R => if R () then 1 else 0
  | n+1, R => total (fun x => count L n (fun v => R (x,v))) L

def Regular (L : List A) (q : Nat) : (n : Nat) → Reln A n → Prop
  | 0, _ => True
  | n+1, R =>
    (∀ v : Word A n, (∃ a : A, R (a,v)) → cnt L (fun a => R (a,v)) = q) ∧
    (∀ a : A, Regular L q n (fun v => R (a,v)))

def Box : (n : Nat) → Reln A n → Prop
  | 0, R => R ()
  | n+1, R => ∃ (a : A) (B : Reln A n), Box n B ∧
        ∀ (x : A) (v : Word A n), R (x,v) ↔ x ≠ a ∧ B v

theorem no_words (L : List A) (n : Nat) (R : Reln A n) (h : ∀ v, ¬ R v) :
    count L n R = 0 := by
  induction n with
  | zero => simp [count,h]
  | succ n ih =>
    rw [count]
    exact (weighted_exact L (fun _ => True) _ 0
      (fun a => by simpa using ih (fun v => R (a,v)) (fun v => h (a,v)))).trans
      (Nat.mul_zero _)

theorem box_count (L : List A) (nd : L.Nodup) (cov : ∀ a, a ∈ L)
    {q : Nat} (sz : L.length = q+1) (n : Nat) (R : Reln A n) (z : Box n R) :
    count L n R = q^n := by
  induction n with
  | zero =>
    rw [Box] at z
    simp [count,z]
  | succ n ih =>
    rw [Box] at z
    obtain ⟨a,B,hB,rule⟩ := z
    have h (x : A) :
        count L n (fun v => R (x,v)) = @ite Nat (x ≠ a) (Classical.propDecidable _) (q^n) 0 := by
      split
      · next hx =>
          have e : (fun v => R (x,v)) = B := by
            funext v
            exact propext (by simp [rule,hx])
          rw [e,ih B hB]
      · next hx => exact no_words _ _ _ (fun v t => hx ((rule x v).mp t).1)
    have c := complement L (fun x => x = a)
    have one := one_letter L nd a (cov a)
    have k : cnt L (fun x => x ≠ a) = q := by
      change cnt L (fun x => x = a) + cnt L (fun x => x ≠ a) = L.length at c
      omega
    rw [count,weighted_exact _ (fun x => x ≠ a) _ _ h,k,Nat.pow_succ']

theorem gap_step (q n : Nat) (pos : 0 < q) :
    q^(n+1) + q^n ≤ q * (q^n + q^(n-1)) := by
  rw [Nat.mul_add, Nat.pow_succ']
  cases n with
  | zero => simpa using pos
  | succ n =>
    rw [Nat.succ_sub_one, Nat.pow_succ']
    exact Nat.le_refl _
    
theorem dichotomy (L : List A) (cov : ∀ a, a ∈ L)
    {q : Nat} (pos : 0 < q) (sz : L.length = q+1)
    (n : Nat) (R : Reln A n) (reg : Regular L q n R) (inh : ∃ w, R w) :
    (count L n R = q^n ∧ Box n R) ∨ q^n + q^(n-1) ≤ count L n R := by
  induction n with
  | zero =>
    obtain ⟨w,h⟩ := inh
    have e : w = () := Subsingleton.elim (α := Unit) _ _
    rw [e] at h
    left
    simp [Box,count,h]
  | succ n ih =>
    rw [Regular] at reg
    obtain ⟨⟨a,v⟩,hav⟩ := inh
    let P : A → Prop := fun x => ∃ u : Word A n, R (x,u)
    have incl (u : Word A n) (x : A) (h : R (x,u)) : P x := ⟨u,h⟩
    have lo := mono L (P := fun x => R (x,v)) (incl v)
    have hi := complement L P
    have cn := reg.1 v ⟨a,hav⟩
    have low : q ≤ cnt L P := by omega
    by_cases eq : cnt L P = q
    · obtain ⟨z,e⟩ := miss L cov P (by omega)
      let B : Reln A n := fun u => R (a,u)
      have act (x : A) (u : Word A n) (g : P x) (t : ∃ w : A, R (w,u)) :
          R (x,u) := by
        apply Classical.byContradiction
        intro bad
        have lt := strict L (P := fun b => R (b,u)) (incl u) (cov x) bad g
        rw [reg.1 u t,eq] at lt
        exact (Nat.lt_irrefl _ lt)
      have rule (x : A) (u : Word A n) : R (x,u) ↔ P x ∧ B u := by
        constructor
        · intro r
          exact ⟨⟨u,r⟩,act a u ⟨v,hav⟩ ⟨x,r⟩⟩
        · intro r
          exact act x u r.1 ⟨a,r.2⟩
      have score (x : A) :
          count L n (fun u => R (x,u)) = if P x then count L n B else 0 := by
        split
        · next hx =>
            have ee : (fun u => R (x,u)) = B := by
              funext u
              exact propext (by rw [rule]; simp [hx])
            rw [ee]
        · next hx => exact no_words _ _ _ (fun u r => hx (incl u x r))
      have expand : count L (n+1) R = q * count L n B := by
        rw [count,weighted_exact L P _ _ score,eq]
      rcases ih B (reg.2 a) ⟨v,hav⟩ with ⟨same,box⟩|large
      · left
        rw [expand,same,Nat.pow_succ',Box]
        exact ⟨rfl,z,B,box,fun x u => by rw [rule,e]⟩
      · right
        rw [expand]
        exact Nat.le_trans (gap_step q n pos) (Nat.mul_le_mul_left q large)
    · right
      have full : cnt L P = q+1 := by omega
      have h (x : A) (hx : P x) : q^n ≤ count L n (fun u => R (x,u)) := by
        rcases ih _ (reg.2 x) hx with ⟨same,_⟩|large <;> omega
      have lower := weighted_lower L P _ _ h
      rw [full,Nat.succ_mul] at lower
      rw [count,Nat.pow_succ']
      exact lower

theorem support_min (L : List A) (cov : ∀ a, a ∈ L)
    {q : Nat} (pos : 0 < q) (sz : L.length = q+1)
    (n : Nat) (R : Reln A n) (reg : Regular L q n R) (inh : ∃ w, R w) :
    q^n ≤ count L n R := by
  rcases dichotomy L cov pos sz n R reg inh with ⟨eq,_⟩|gap <;> omega

theorem equality_iff (L : List A) (nd : L.Nodup) (cov : ∀ a, a ∈ L)
    {q : Nat} (pos : 0 < q) (sz : L.length = q+1)
    (n : Nat) (R : Reln A n) (reg : Regular L q n R) (inh : ∃ w, R w) :
    count L n R = q^n ↔ Box n R := by
  refine ⟨fun h => ?_,box_count L nd cov sz n R⟩
  rcases dichotomy L cov pos sz n R reg inh with ⟨_,box⟩|gap
  · exact box
  · have t : 0 < q^(n-1) := Nat.pow_pos pos
    omega

theorem nonbox_gap (L : List A) (cov : ∀ a, a ∈ L)
    {q : Nat} (pos : 0 < q) (sz : L.length = q+1)
    (n : Nat) (R : Reln A (n+1)) (reg : Regular L q (n+1) R) (inh : ∃ w, R w)
    (bad : ¬ Box (n+1) R) :
    (q+1) * q^n ≤ count L (n+1) R := by
  rcases dichotomy L cov pos sz _ R reg inh with ⟨_,box⟩|gap
  · exact False.elim (bad box)
  · rw [Nat.succ_sub_one,Nat.pow_succ'] at gap
    rw [Nat.succ_mul]
    exact gap

theorem full_projection (L : List A) (cov : ∀ a, a ∈ L)
    {q : Nat} (pos : 0 < q) (sz : L.length = q+1)
    (n : Nat) (R : Reln A (n+1)) (reg : Regular L q (n+1) R)
    (full : ∀ a : A, ∃ v : Word A n, R (a,v)) :
    (q+1) * q^n ≤ count L (n+1) R := by
  rw [Regular] at reg
  have h (x : A) (_ : True) :=
    support_min L cov pos sz n (fun u => R (x,u)) (reg.2 x) (full x)
  have lower := weighted_lower L (fun _ => True) _ _ h
  have all : cnt L (fun _ => True) = q+1 := by
    rw [← filter_count]
    rw [List.filter_eq_self.mpr (by simp)]
    exact sz
  rw [all] at lower
  exact lower

theorem sharp_two (L : List A) (nd : L.Nodup) (cov : ∀ a, a ∈ L)
    {q : Nat} (sz : L.length = q+1) :
    let R : Reln A 2 := fun w => w.1 ≠ w.2.1
    Regular L q 2 R ∧ count L 2 R = (q+1)*q := by
  have ne (a : A) : cnt L (fun x => x ≠ a) = q := by
    have c := complement L (fun x => x = a)
    have one := one_letter L nd a (cov a)
    change cnt L (fun x => x = a) + cnt L (fun x => x ≠ a) = L.length at c
    omega
  intro R
  constructor
  · rw [Regular]
    refine ⟨fun v _ => ne v.1,fun a => ?_⟩
    rw [Regular]
    refine ⟨fun v _ => ?_,fun _ => by simp [Regular]⟩
    change cnt L (fun x => a ≠ x) = q
    have e : (fun x => a ≠ x) = (fun x => x ≠ a) := by
      funext x
      exact propext ne_comm
    rw [e,ne]
  · have row (a : A) : count L 1 (fun v => R (a,v)) = q := by
      have box : Box 1 (fun v => R (a,v)) := by
        rw [Box]
        refine ⟨a,fun _ => True,by simp [Box],fun x _ => ?_⟩
        change a ≠ x ↔ x ≠ a ∧ True
        simp [ne_comm]
      simpa using box_count L nd cov sz _ _ box
    have all : cnt L (fun _ => True) = q+1 := by
      rw [← filter_count,List.filter_eq_self.mpr (by simp)]
      exact sz
    rw [count,weighted_exact L (fun _ => True) _ q (by simpa using row),all]

#print axioms mono
#print axioms strict
#print axioms filter_count
#print axioms complement
#print axioms empty
#print axioms miss
#print axioms one_letter
#print axioms weighted_lower
#print axioms weighted_exact
#print axioms no_words
#print axioms box_count
#print axioms gap_step
#print axioms dichotomy
#print axioms support_min
#print axioms equality_iff
#print axioms nonbox_gap
#print axioms full_projection
#print axioms sharp_two
end
end BoxCount

