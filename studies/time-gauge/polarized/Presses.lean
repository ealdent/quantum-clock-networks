import Handing
import Trains

/- **Products of the metric.** The metric at an instant, followed by a damping of more than one unit, is an operator that takes damped states to damped states. So it can be applied again and again. What such products see of a wave is given by the rule of `Trains`. The dampings appear there as real parts of the instants. The formula for sharp instants is the continuation to dampings of the amount zero. -/
namespace Presses
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Pulse Handing Trains
open scoped ComplexConjugate InnerProductSpace

variable {r : ℝ}

/-- The point of the wave that is made. -/
def spot' (hr : 1 < r) (t : ℝ) : Right := ⟨r - t * Complex.I, by simp; linarith⟩

theorem made_deep (hr : 1 < r) (t : ℝ) (a c : Bool) (x : Waves) : create a c (spot' hr t) (slide (ahead r (by linarith)) x) ∈ Deep (1 / 2) := by
  let κ := r / 2
  have k1 : 1 / 2 < κ := by simp only [κ]; linarith
  refine ⟨ahead κ (by linarith), by show 1 / 2 < (κ : ℂ).re; rwa [Complex.ofReal_re], create a c ⟨κ - t * Complex.I, by simpa using k1⟩ (slide (ahead κ (by linarith)) x), ?_⟩
  refine (move_entry _ a c _ _).trans ?_
  have two : (κ : ℂ) + κ = r := by simp only [κ]; push_cast; ring
  have e : shifted (ahead κ (by linarith)) ⟨κ - t * Complex.I, by simpa using k1⟩ = spot' hr t := Subtype.ext (by
    show (κ : ℂ) - t * Complex.I + κ = r - t * Complex.I
    linear_combination two)
  have f : slide (ahead κ (by linarith)) (slide (ahead κ (by linarith)) x) = slide (ahead r (by linarith)) x := by
    rw [slide_add]
    congr 2
    exact Subtype.ext two
  rw [e]
  exact congrArg (entry a c (spot' hr t)) f

/-- **The metric at the instant `t`, followed by a damping of the amount `r`.** -/
noncomputable def press (hr : 1 < r) (t : ℝ) (a b : Bool) : Deep (1 / 2) →ₗ[ℂ] Deep (1 / 2) where
  toFun u := ∑ c, ⟨create a c (spot' hr t) (slide (ahead r (by linarith)) (feel b c t u)), made_deep hr t a c _⟩
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Subtype.ext ?_
    show create a c _ (slide _ (feel b c t (u + v))) = create a c _ (slide _ (feel b c t u)) + create a c _ (slide _ (feel b c t v))
    rw [feel_add, map_add, map_add]
  map_smul' k u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => Subtype.ext ?_
    show create a c _ (slide _ (feel b c t (k • u))) = k • create a c _ (slide _ (feel b c t u))
    rw [feel_smul, map_smul, map_smul]

theorem slid (hr : 1 < r) (v : Waves) : slide (ahead r (by linarith)) v ∈ Deep (1 / 2) := ⟨ahead r (by linarith), by show 1 / 2 < (r : ℂ).re; rw [Complex.ofReal_re]; linarith, v, rfl⟩

/-- Its overlaps are those of the metric with a damped state. -/
theorem press_inner (hr : 1 < r) (t : ℝ) (a b : Bool) (v : Waves) (u : Deep (1 / 2)) : ⟪v, (press hr t a b u).1⟫_ℂ = metric t a b ⟨slide (ahead r (by linarith)) v, slid hr v⟩ u := by
  have h : 1 / 2 < (ahead r (by linarith)).1.re := by show 1 / 2 < (r : ℂ).re; rw [Complex.ofReal_re]; linarith
  have e : (press hr t a b u).1 = ∑ c, create a c (spot' hr t) (slide (ahead r (by linarith)) (feel b c t u)) :=
    map_sum (Deep (1 / 2)).subtype (fun c : Bool => (⟨create a c (spot' hr t) (slide (ahead r (by linarith)) (feel b c t u)), made_deep hr t a c _⟩ : Deep (1 / 2))) Finset.univ
  rw [e, inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have b1 : (ahead r (by linarith)).bar = ahead r (by linarith) := ahead_bar _
  have b2 : (spot t (ahead r (by linarith)) h).bar = spot' hr t := Subtype.ext (by
    show conj ((t : ℂ) * Complex.I + (r : ℂ)) = r - t * Complex.I
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring)
  have b3 : (spot' hr t).bar = spot t (ahead r (by linarith)) h := by
    rw [← b2]
    exact Subtype.ext (Complex.conj_conj _)
  rw [feel_eq a c t _ h rfl, slide_inner, b1, ← inner_conj_symm, adjoint, inner_conj_symm, b3]

/-- **The damped metric passes a wave** by the rule of `Handing.law`. The wave is damped, too. -/
theorem press_law (hr : 1 < r) (t : ℝ) (a b c d : Bool) {y : Right} (hy : 1 < y.1.re) (u : Deep (1 / 2)) (m : create c d y u.1 ∈ Deep (1 / 2)) {s : ℂ} (hs : s = y.1 + t * Complex.I) :
    (press hr t a b ⟨create c d y u.1, m⟩).1 = (s / (s ^ 2 - 1)) • ((s - 1) • create c d (shifted (ahead r (by linarith)) y) (press hr t a b u).1
      + create a d (shifted (ahead r (by linarith)) y) (press hr t c b u).1 + create b d (shifted (ahead r (by linarith)) y) (press hr t a c u).1) := by
  refine ext_inner_left ℂ fun v => ?_
  have bars : (shifted (ahead r (by linarith)) y).bar = shifted (ahead r (by linarith)) y.bar := Subtype.ext (by
    show conj (y.1 + (r : ℂ)) = conj y.1 + r
    rw [map_add, Complex.conj_ofReal])
  have one : ∀ (c' d' a' b' : Bool), ⟪v, create c' d' (shifted (ahead r (by linarith)) y) (press hr t a' b' u).1⟫_ℂ = metric t a' b' ⟨remove c' d' y.bar (slide (ahead r (by linarith)) v), remove_deep c' d' _ (slid hr v)⟩ u := fun c' d' a' b' => by
    rw [← inner_conj_symm, adjoint, inner_conj_symm, press_inner, bars]
    exact congrArg (fun x => metric t a' b' x u) (Subtype.ext (lower_move _ c' d' y.bar v).symm)
  rw [press_inner, law t a b c d hy _ u m hs, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, one, one, one]

variable {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ j, 1 < ρ j) (t : Fin n → ℝ)

/-- **The product**: the metric at the instants of the list, one after the other, each with its damping. The first in the list acts first. -/
noncomputable def runs : List (Fin n) → Row n → (Deep (1 / 2) →ₗ[ℂ] Deep (1 / 2))
  | [], _ => LinearMap.id
  | j :: l, B => runs l B ∘ₗ press (hρ j) (t j) (B j).1 (B j).2

/-- What the product sees between empty space and a state. -/
noncomputable def view (l : List (Fin n)) (u : Deep (1 / 2)) : Sheet n := fun B => ⟪empty, (runs ρ hρ t l B u).1⟫_ℂ

/-- The instants with the dampings that come before them. -/
noncomputable def clock : List (Fin n) → Fin n → ℂ
  | [], _ => 0
  | j :: l, i => if i = j then t j * Complex.I else ρ j + clock l i

variable {ρ hρ t}

theorem runs_update (l : List (Fin n)) {j : Fin n} (h : j ∉ l) (B : Row n) (x : Bool × Bool) : runs ρ hρ t l (Function.update B j x) = runs ρ hρ t l B := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h1, h2⟩ : j ≠ i ∧ j ∉ l := not_or.mp fun e => h (List.mem_cons.mpr e)
    rw [runs, runs, ih h2, Function.update_of_ne h1.symm]

theorem chain_update (s : Fin n → ℂ) (l : List (Fin n)) {j : Fin n} (h : j ∉ l) (x : Bool × Bool) : ∀ c d (V : Sheet n) (B : Row n), chain s l c d V (Function.update B j x) = chain s l c d (fun B => V (Function.update B j x)) B := by
  induction l with
  | nil =>
    intro c d V B
    rw [chain, Matrix.one_apply]
    split_ifs <;> rfl
  | cons i l ih =>
    obtain ⟨h1, h2⟩ : j ≠ i ∧ j ∉ l := not_or.mp fun e => h (List.mem_cons.mpr e)
    intro c d V B
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, site_apply, swap_apply, Function.update_of_ne h1.symm, Function.update_comm h1, ih h2]

theorem chain_same {s s' : Fin n → ℂ} (l : List (Fin n)) (h : ∀ j ∈ l, s j = s' j) : chain s l = chain s' l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [chain, chain, ih fun i hi => h i (List.mem_cons_of_mem _ hi), h j List.mem_cons_self]

theorem view_add (l : List (Fin n)) (u v : Deep (1 / 2)) : view ρ hρ t l (u + v) = view ρ hρ t l u + view ρ hρ t l v := by
  funext B
  show ⟪empty, (runs ρ hρ t l B (u + v)).1⟫_ℂ = _
  rw [map_add]
  exact inner_add_right _ _ _

theorem view_smul (l : List (Fin n)) (k : ℂ) (u : Deep (1 / 2)) : view ρ hρ t l (k • u) = k • view ρ hρ t l u := by
  funext B
  show ⟪empty, (runs ρ hρ t l B (k • u)).1⟫_ℂ = _
  rw [map_smul]
  exact inner_smul_right _ _ _

/-- **What a product sees of one more wave** is given by the rule of the instants. -/
theorem view_create (l : List (Fin n)) (nd : l.Nodup) : ∀ (c d : Bool) {y : Right} (hy : 1 < y.1.re) (u : Deep (1 / 2)), view ρ hρ t l ⟨create c d y u.1, create_deep c d hy u⟩ = chain (fun j => y.1 + clock ρ t l j) l c d (view ρ hρ t l u) := by
  induction l with
  | nil =>
    intro c d y hy u
    funext B
    rw [chain, Matrix.one_apply]
    show ⟪empty, create c d y u.1⟫_ℂ = _
    rw [← inner_conj_symm, adjoint, inner_conj_symm]
    have : remove c d y.bar empty = if c = d then empty else 0 := lower_vac c d y.bar
    rw [this]
    split_ifs
    · rfl
    · rw [inner_zero_left]; rfl
  | cons j l ih =>
    intro c d y hy u
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    funext B
    have hy' : 1 < (shifted (ahead (ρ j) (by linarith [hρ j])) y).1.re := by
      show 1 < (y.1 + (ρ j : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [hρ j]
    have tail : ∀ c' d' (V : Sheet n) (B : Row n), chain (fun i => y.1 + clock ρ t (j :: l) i) l c' d' V B = chain (fun i => (shifted (ahead (ρ j) (by linarith [hρ j])) y).1 + clock ρ t l i) l c' d' V B := fun c' d' V B => by
      rw [chain_same l fun i hi => ?_]
      have ne : i ≠ j := fun e => h1 (by rwa [e] at hi)
      rw [clock, if_neg ne]
      show y.1 + (ρ j + clock ρ t l i) = y.1 + ρ j + clock ρ t l i
      ring
    have step : ∀ (x : Bool × Bool) (c' : Bool), chain (fun i => y.1 + clock ρ t (j :: l) i) l c' d (view ρ hρ t (j :: l) u) (Function.update B j x) =
        view ρ hρ t l ⟨create c' d (shifted (ahead (ρ j) (by linarith [hρ j])) y) (press (hρ j) (t j) x.1 x.2 u).1, create_deep c' d hy' _⟩ B := fun x c' => by
      rw [tail, chain_update _ l h1, ih h2 c' d hy']
      refine congrArg (fun V => chain _ l c' d V B) (funext fun B' => ?_)
      show ⟪empty, (runs ρ hρ t l (Function.update B' j x) (press (hρ j) (t j) (Function.update B' j x j).1 (Function.update B' j x j).2 u)).1⟫_ℂ = _
      rw [runs_update l h1, Function.update_self]
      rfl
    have whole : press (hρ j) (t j) (B j).1 (B j).2 ⟨create c d y u.1, create_deep c d hy u⟩ = ((y.1 + t j * Complex.I) / ((y.1 + t j * Complex.I) ^ 2 - 1)) • ((y.1 + t j * Complex.I - 1) •
        (⟨create c d (shifted (ahead (ρ j) (by linarith [hρ j])) y) (press (hρ j) (t j) (B j).1 (B j).2 u).1, create_deep c d hy' _⟩ : Deep (1 / 2))
        + ⟨create (B j).1 d (shifted (ahead (ρ j) (by linarith [hρ j])) y) (press (hρ j) (t j) c (B j).2 u).1, create_deep _ d hy' _⟩ + ⟨create (B j).2 d (shifted (ahead (ρ j) (by linarith [hρ j])) y) (press (hρ j) (t j) (B j).1 c u).1, create_deep _ d hy' _⟩) :=
      Subtype.ext (press_law (hρ j) (t j) (B j).1 (B j).2 c d hy u _ rfl)
    have s0 : y.1 + clock ρ t (j :: l) j = y.1 + t j * Complex.I := by rw [clock, if_pos rfl]
    show view ρ hρ t l (press (hρ j) (t j) (B j).1 (B j).2 ⟨create c d y u.1, create_deep c d hy u⟩) B = _
    have same := step (B j) c
    rw [Function.update_eq_self] at same
    rw [whole, view_smul, view_add, view_add, view_smul]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← same, ← step (c, (B j).2) (B j).1, ← step ((B j).1, c) (B j).2]
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, site_apply, swap_apply, s0]
    rcases B j with ⟨a, b⟩
    cases a <;> cases b <;> cases c <;> simp <;> ring

/-- **What a product sees of any waves**: the formula of `Trains.look`, with the instants moved by the dampings. The numbers for empty space are the mean values of the product there. -/
theorem products (l : List (Fin n)) (nd : l.Nodup) (w : Word Place) (h : ∀ p ∈ w, 1 < p.1.1.1.re) :
    view ρ hρ t l ⟨state (word w), word_deep w h⟩ = look l (clock ρ t l) (view ρ hρ t l ⟨empty, empty_deep _⟩) (w.map fun l => ((l.1.1.1, l.1.2), l.2)) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    rw [List.map_cons, look, ← ih fun l hl => h l (List.mem_cons_of_mem _ hl)]
    refine Eq.trans ?_ (view_create l nd a b (h _ List.mem_cons_self) _)
    refine congrArg (view ρ hρ t l) (Subtype.ext ?_)
    show state (word (((z, a), b) :: w)) = _
    rw [← put_word]
    rfl

#print axioms made_deep
#print axioms slid
#print axioms press_inner
#print axioms press_law
#print axioms runs_update
#print axioms chain_update
#print axioms chain_same
#print axioms view_add
#print axioms view_smul
#print axioms view_create
#print axioms products
end Presses
