import Conjugate
import Trains

/- **Matrix elements between waves.** What an observable sees between two states with waves can be reduced to what it sees between empty space and waves. The waves of the state on the left are carried through the observable and are taken away from the state on the right. On the way they appear as waves on the other side of the plane. -/
namespace Carry
open Swaps Mirror Weave Entries Relations Conjugate
open Trains (Script)
open scoped ComplexConjugate

/-- A script with its points as complex numbers. -/
def plain (w : Word Place) : Script := w.map fun l => ((l.1.1.1, l.1.2), l.2)

/-- One if all waves of a script keep their directions, zero otherwise. -/
def even (w : Script) : ℂ := (w.map fun p => if p.1.2 = p.2 then (1 : ℂ) else 0).prod

theorem even_cons (l : (ℂ × Bool) × Bool) (w : Script) : even (l :: w) = (if l.1.2 = l.2 then 1 else 0) * even w := by simp only [even, List.map_cons, List.prod_cons]

theorem even_plain (w : Word Place) : even (plain w) = ends w := by
  induction w with
  | nil => simp [even, plain, ends]
  | cons l w ih =>
    obtain ⟨⟨z, a⟩, b⟩ := l
    rw [show plain (((z, a), b) :: w) = ((z.1, a), b) :: plain w from rfl, even_cons, ih, ends]
    split_ifs <;> simp

/-- Combinations of scripts. -/
abbrev Scripts := Script →₀ ℂ

/-- A letter in front of every script. -/
noncomputable def front (l : (ℂ × Bool) × Bool) : Scripts →ₗ[ℂ] Scripts := Finsupp.lmapDomain ℂ ℂ (List.cons l)

/-- **The waves on the left are carried to the right.** -/
noncomputable def expand : Word Place → (Acts →ₗ[ℂ] Scripts)
  | [] => Finsupp.lmapDomain ℂ ℂ plain
  | ((y, c), d) :: v => ∑ m, (Trains.sign c * Trains.sign m) • (front ((-conj y.1, !m), !c) ∘ₗ expand v ∘ₗ wipe m d (conj y.1))

/-- What a function of scripts gives between two states. -/
noncomputable def element (f : Script → ℂ) (v : Word Place) (u : Acts) : ℂ := Finsupp.linearCombination ℂ f (expand v u)

theorem lift_front (f : Script → ℂ) (l : (ℂ × Bool) × Bool) (x : Scripts) : Finsupp.linearCombination ℂ f (front l x) = Finsupp.linearCombination ℂ (fun w => f (l :: w)) x := by
  rw [front, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

theorem element_nil (f : Script → ℂ) (w : Word Place) : element f [] (word w) = f (plain w) := by
  simp [element, expand, word, Finsupp.mapDomain_single]

theorem element_add (f : Script → ℂ) (v : Word Place) (x y : Acts) : element f v (x + y) = element f v x + element f v y := by simp only [element, map_add]

theorem element_smul (f : Script → ℂ) (v : Word Place) (k : ℂ) (x : Acts) : element f v (k • x) = k * element f v x := by simp only [element, map_smul, smul_eq_mul]

theorem element_zero (f : Script → ℂ) (v : Word Place) : element f v 0 = 0 := by simp only [element, map_zero]

theorem element_cons (f : Script → ℂ) (y : Right) (c d : Bool) (v : Word Place) (u : Acts) :
    element f (((y, c), d) :: v) u = ∑ m, Trains.sign c * Trains.sign m * element (fun w => f (((-conj y.1, !m), !c) :: w)) v (wipe m d (conj y.1) u) := by
  simp only [element, expand, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, lift_front, smul_eq_mul]

theorem element_mul (k : ℂ) (f : Script → ℂ) (v : Word Place) (u : Acts) : element (fun w => k * f w) v u = k * element f v u := by
  simp only [element, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem element_plus (f g : Script → ℂ) (v : Word Place) (u : Acts) : element (fun w => f w + g w) v u = element f v u + element g v u := by
  simp only [element, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **If the waves are not seen, the matrix elements are those of the number one.** -/
theorem element_even (v : Word Place) : ∀ u : Acts, element even v u = meet (bar facing (word v)) u := by
  induction v with
  | nil =>
    intro u
    rw [bar_word, show mirror facing ([] : Word Place) = [] from rfl, show word ([] : Word Place) = bare from rfl, meet_bare]
    induction u using every with
    | zero => rw [element_zero, map_zero]
    | add x y hx hy => rw [element_add, map_add, hx, hy]
    | mul k x hx => rw [element_smul, map_smul, hx, smul_eq_mul]
    | one w => rw [element_nil, even_plain, Entries.close, spread_word]
  | cons l v ih =>
    intro u
    obtain ⟨⟨y, c⟩, d⟩ := l
    rw [element_cons, ← put_word, bar_put, facing, meet_put, ← ih]
    have e : ∀ m, element (fun w => even (((-conj y.1, !m), !c) :: w)) v (wipe m d (conj y.1) u) = (if m = c then 1 else 0) * element even v (wipe m d (conj y.1) u) := fun m => by
      rw [← element_mul]
      congr 1
      funext w
      rw [even_cons]
      cases m <;> cases c <;> rfl
    simp only [e, Fintype.sum_bool]
    show _ = element even v (wipe c d (conj y.1) u)
    cases c <;> simp [Trains.sign]

/-- The combinations of words with points in a given set. -/
def within (H : Set ℂ) : Submodule ℂ Acts := Finsupp.supported ℂ ℂ {w : Word Place | ∀ l ∈ w, l.1.1.1 ∈ H}

variable {H : Set ℂ}

theorem word_within {w : Word Place} (h : ∀ l ∈ w, l.1.1.1 ∈ H) : word w ∈ within H := Finsupp.single_mem_supported ℂ 1 h

theorem within_every {p : Acts → Prop} (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ (k : ℂ) x, p x → p (k • x)) (one : ∀ w : Word Place, (∀ l ∈ w, l.1.1.1 ∈ H) → p (word w)) {x : Acts} (h : x ∈ within H) : p x := by
  rw [within, Finsupp.supported_eq_span_single] at h
  exact Submodule.span_induction (fun _ ⟨w, hw, e⟩ => e ▸ one w hw) zero (fun x y _ _ => add x y) (fun k x _ => mul k x) h

theorem put_within {z : Right} (a b : Bool) (hz : z.1 ∈ H) {x : Acts} (h : x ∈ within H) : put ((z, a), b) x ∈ within H := by
  refine within_every (p := fun x => put ((z, a), b) x ∈ within H) ?_ (fun x y hx hy => ?_) (fun k x hx => ?_) (fun w hw => ?_) h <;> beta_reduce
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hx hy
  · rw [map_smul]; exact Submodule.smul_mem _ k hx
  · rw [put_word]
    exact word_within fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ hz) (hw l)

/-- To take a wave away from a word does not move the points of the others. -/
theorem wipe_word_within (y : ℂ) (w : Word Place) (hw : ∀ l ∈ w, l.1.1.1 ∈ H) : ∀ a b : Bool, wipe a b y (word w) ∈ within H := by
  induction w with
  | nil =>
    intro a b
    show wipe a b y bare ∈ _
    rw [wipe_bare]
    split_ifs
    · exact word_within (by simp)
    · exact zero_mem _
  | cons l w ih =>
    intro a b
    obtain ⟨⟨z, c⟩, d⟩ := l
    have ih' := ih fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have hz : z.1 ∈ H := hw ((z, c), d) List.mem_cons_self
    have P : ∀ c d a b, put ((z, c), d) (wipe a b y (word w)) ∈ within H := fun c d a b => put_within c d hz (ih' a b)
    have Q : ∀ k c d a b, k • put ((z, c), d) (wipe a b y (word w)) ∈ within H := fun k c d a b => Submodule.smul_mem _ k (P c d a b)
    rw [← put_word, wipe_put]
    refine Submodule.smul_mem _ _ (add_mem (add_mem (Q _ c d a b) (Q _ a d c b)) ?_)
    split_ifs
    · exact Submodule.sum_mem _ fun m _ => add_mem (Q _ c m a m) (P a m c m)
    · exact zero_mem _

/-- The same for combinations. -/
theorem wipe_within (y : ℂ) {x : Acts} (h : x ∈ within H) (a b : Bool) : wipe a b y x ∈ within H := by
  refine within_every (p := fun x => wipe a b y x ∈ within H) ?_ (fun x y hx hy => ?_) (fun k x hx => ?_) (fun w hw => ?_) h <;> beta_reduce
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hx hy
  · rw [map_smul]; exact Submodule.smul_mem _ k hx
  · exact wipe_word_within y w hw a b

/-- Two functions that agree on the scripts with points in a set have the same matrix elements between waves that lie there. The waves on the left lie there after they went to the other side. -/
theorem element_same (v : Word Place) : ∀ {f g : Script → ℂ} {x : Acts}, (∀ l ∈ v, -conj l.1.1.1 ∈ H) → x ∈ within H → (∀ s : Script, (∀ l ∈ s, l.1.1 ∈ H) → f s = g s) → element f v x = element g v x := by
  induction v with
  | nil =>
    intro f g x _ hx h
    refine within_every (p := fun x => element f [] x = element g [] x) ?_ (fun x y hx hy => ?_) (fun k x hx => ?_) (fun w hw => ?_) hx <;> beta_reduce
    · rw [element_zero, element_zero]
    · rw [element_add, element_add, hx, hy]
    · rw [element_smul, element_smul, hx]
    · rw [element_nil, element_nil]
      refine h _ fun l hl => ?_
      obtain ⟨l', h', rfl⟩ := List.mem_map.mp hl
      exact hw l' h'
  | cons l v ih =>
    intro f g x hv hx h
    obtain ⟨⟨y, c⟩, d⟩ := l
    rw [element_cons, element_cons]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (ih (fun l hl => hv l (List.mem_cons_of_mem _ hl)) (wipe_within _ hx m d) fun s hs => h _ fun l hl => ?_)
    exact (List.mem_cons.mp hl).elim (fun e => e ▸ hv ((y, c), d) List.mem_cons_self) (hs l)

/-- With empty space on the right only the scripts on the other side are left. -/
theorem element_bare (v : Word Place) : ∀ f : Script → ℂ, element f v bare = Trains.signs (plain v) * f (Trains.over (plain v)) := by
  induction v with
  | nil =>
    intro f
    rw [show (bare : Acts) = word [] from rfl, element_nil]
    simp [plain, Trains.signs, Trains.over]
  | cons l v ih =>
    intro f
    obtain ⟨⟨y, c⟩, d⟩ := l
    have e : ∀ m, element (fun w => f (((-conj y.1, !m), !c) :: w)) v (wipe m d (conj y.1) bare) = if m = d then Trains.signs (plain v) * f (((-conj y.1, !m), !c) :: Trains.over (plain v)) else 0 := fun m => by
      rw [wipe_bare]
      split_ifs
      · exact ih _
      · exact element_zero _ _
    have g : Trains.signs (plain (((y, c), d) :: v)) = Trains.sign c * Trains.sign d * Trains.signs (plain v) := by simp [plain, Trains.signs]
    have o : Trains.over (plain (((y, c), d) :: v)) = ((-conj y.1, !d), !c) :: Trains.over (plain v) := rfl
    rw [element_cons, g, o]
    simp only [e, Fintype.sum_bool]
    cases d <;> simp [mul_assoc]

#print axioms even_cons
#print axioms even_plain
#print axioms lift_front
#print axioms element_nil
#print axioms element_add
#print axioms element_smul
#print axioms element_zero
#print axioms element_cons
#print axioms element_mul
#print axioms element_plus
#print axioms element_even
#print axioms word_within
#print axioms within_every
#print axioms put_within
#print axioms wipe_word_within
#print axioms wipe_within
#print axioms element_same
#print axioms element_bare
end Carry
