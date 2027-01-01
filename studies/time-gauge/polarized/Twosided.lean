import Presses
import Carry

/- **Products of the metric between any two states with waves.** The waves on the left are carried through the product, too. So the matrix elements of a product between waves are given by the mean values in empty space and by the rule of `Trains`, as described in `Carry.element`. -/
namespace Twosided
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Handing Trains Presses Carry
open scoped ComplexConjugate InnerProductSpace

variable {r : ℝ}

/-- **The damped metric passes a wave that is taken away on its left.** -/
theorem press_remove (hr : 1 < r) (t : ℝ) (a b c d : Bool) (y : Right) (u : Deep (1 / 2)) {s : ℂ} (hs : s = -(y.1 + r) + t * Complex.I) :
    remove c d y (press hr t a b u).1 = (s / (s ^ 2 - 1)) • ((s + 1) • (press hr t a b ⟨remove c d (shifted (ahead r (by linarith)) y) u.1, remove_deep c d _ u.2⟩).1
      - (press hr t a c ⟨remove b d (shifted (ahead r (by linarith)) y) u.1, remove_deep b d _ u.2⟩).1 - (press hr t c b ⟨remove a d (shifted (ahead r (by linarith)) y) u.1, remove_deep a d _ u.2⟩).1) := by
  refine ext_inner_left ℂ fun v => ?_
  let Y := shifted (ahead r (by linarith)) y
  let v' : Deep (1 / 2) := ⟨slide (ahead r (by linarith)) v, slid hr v⟩
  have Yre : 1 < Y.bar.1.re := by
    show 1 < (conj (y.1 + (r : ℂ))).re
    rw [Complex.conj_re, Complex.add_re, Complex.ofReal_re]
    linarith [y.2]
  have up : slide (ahead r (by linarith)) (create c d y.bar v) = create c d Y.bar v'.1 := by
    refine (move_entry _ c d y.bar v).trans ?_
    have : shifted (ahead r (by linarith)) y.bar = Y.bar := Subtype.ext (by
      show conj y.1 + (r : ℂ) = conj (y.1 + r)
      rw [map_add, Complex.conj_ofReal])
    rw [this]
    rfl
  have m := create_deep c d Yre v'
  have flipped : ∀ (a b c d : Bool), metric t b a ⟨remove c d Y.bar.bar u.1, remove_deep c d _ u.2⟩ v' = conj ⟪v, (press hr t a b ⟨remove c d Y u.1, remove_deep c d _ u.2⟩).1⟫_ℂ := fun a b c d => by
    rw [press_inner, metric_conj]
    refine congrArg (fun x => metric t b a x v') (Subtype.ext ?_)
    show remove c d Y.bar.bar u.1 = remove c d Y u.1
    rw [show Y.bar.bar = Y from Subtype.ext (Complex.conj_conj _)]
  have l := law t b a c d Yre u v' m rfl
  rw [flipped, flipped, flipped] at l
  have start : ⟪v, remove c d y (press hr t a b u).1⟫_ℂ = conj (metric t b a u ⟨create c d Y.bar v'.1, m⟩) := by
    rw [metric_conj]
    have := adjoint c d y.bar v (press hr t a b u).1
    rw [show y.bar.bar = y from Subtype.ext (Complex.conj_conj _)] at this
    rw [← this, press_inner]
    exact congrArg (fun x => metric t a b x u) (Subtype.ext up)
  have sc : conj (Y.bar.1 + t * Complex.I) = -s := by
    show conj (conj (y.1 + (r : ℂ)) + t * Complex.I) = -s
    rw [map_add, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, hs]
    ring
  rw [start, l]
  simp only [map_mul, map_add, map_div₀, map_sub, map_pow, map_one, sc, Complex.conj_conj, inner_smul_right, inner_sub_right]
  rw [neg_sq]
  ring

variable {n : ℕ} {ρ : Fin n → ℝ} {hρ : ∀ j, 1 < ρ j} {t : Fin n → ℝ}

/-- What the product sees between a state on the left and a state on the right. -/
noncomputable def sight (ρ : Fin n → ℝ) (hρ : ∀ j, 1 < ρ j) (t : Fin n → ℝ) (v : Waves) (l : List (Fin n)) (u : Deep (1 / 2)) : Sheet n := fun B => ⟪v, (runs ρ hρ t l B u).1⟫_ℂ

/-- All dampings together. -/
def total (ρ : Fin n → ℝ) (l : List (Fin n)) : ℝ := (l.map ρ).sum

theorem total_nonneg (hρ : ∀ j, 1 < ρ j) (l : List (Fin n)) : 0 ≤ total ρ l := List.sum_nonneg fun x hx => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  linarith [hρ j]

/-- A wave after all dampings. -/
def past (hρ : ∀ j, 1 < ρ j) (l : List (Fin n)) (y : Right) : Right := shifted (ahead (total ρ l) (total_nonneg hρ l)) y

theorem sight_add (v : Waves) (l : List (Fin n)) (x y : Deep (1 / 2)) : sight ρ hρ t v l (x + y) = sight ρ hρ t v l x + sight ρ hρ t v l y := by
  funext B
  show ⟪v, (runs ρ hρ t l B (x + y)).1⟫_ℂ = _
  rw [map_add]
  exact inner_add_right _ _ _

theorem sight_smul (v : Waves) (l : List (Fin n)) (k : ℂ) (x : Deep (1 / 2)) : sight ρ hρ t v l (k • x) = k • sight ρ hρ t v l x := by
  funext B
  show ⟪v, (runs ρ hρ t l B (k • x)).1⟫_ℂ = _
  rw [map_smul]
  exact inner_smul_right _ _ _

/-- **A product passes a wave that is taken away on its left**, by the rule for the other side of the plane. -/
theorem runs_remove (v : Waves) (l : List (Fin n)) (nd : l.Nodup) : ∀ (c d : Bool) (y : Right) (u : Deep (1 / 2)) (B : Row n), ⟪v, remove c d y (runs ρ hρ t l B u).1⟫_ℂ =
    ∑ m, Trains.sign c * Trains.sign m * chain (fun j => -(past hρ l y).1 + clock ρ t l j) l (!m) (!c) (sight ρ hρ t v l ⟨remove m d (past hρ l y) u.1, remove_deep m d _ u.2⟩) B := by
  induction l with
  | nil =>
    intro c d y u B
    have e : ∀ m, chain (fun j => -(past hρ [] y).1 + clock ρ t [] j) [] (!m) (!c) (sight ρ hρ t v [] ⟨remove m d (past hρ [] y) u.1, remove_deep m d _ u.2⟩) B = if m = c then ⟪v, remove m d y u.1⟫_ℂ else 0 := fun m => by
      have p0 : past hρ [] y = y := Subtype.ext (by
        show y.1 + ((total ρ [] : ℝ) : ℂ) = y.1
        simp [total])
      rw [chain, Matrix.one_apply, p0]
      cases m <;> cases c <;> rfl
    simp only [e, Fintype.sum_bool]
    show ⟪v, remove c d y u.1⟫_ℂ = _
    cases c <;> simp [Trains.sign]
  | cons j l ih =>
    intro c d y u B
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    let Y := past hρ l y
    let Z := past hρ (j :: l) y
    have ZY : Z = shifted (ahead (ρ j) (by linarith [hρ j])) Y := Subtype.ext (by
      show y.1 + ((total ρ (j :: l) : ℝ) : ℂ) = y.1 + ((total ρ l : ℝ) : ℂ) + (ρ j : ℂ)
      rw [total, List.map_cons, List.sum_cons, ← total]
      push_cast
      ring)
    have ZY' : Z.1 = Y.1 + ρ j := by rw [ZY]; rfl
    -- one instant fixed, the others as given by the sheet
    let F : Bool → Bool × Bool → Sheet n := fun m x => sight ρ hρ t v l (press (hρ j) (t j) x.1 x.2 ⟨remove m d Z u.1, remove_deep m d _ u.2⟩)
    have tail : ∀ c' d' (V : Sheet n) (B : Row n), chain (fun i => -Z.1 + clock ρ t (j :: l) i) l c' d' V B = chain (fun i => -Y.1 + clock ρ t l i) l c' d' V B := fun c' d' V B => by
      rw [chain_same l fun i hi => ?_]
      have ne : i ≠ j := fun e => h1 (by rwa [e] at hi)
      rw [clock, if_neg ne, ZY']
      ring
    have step : ∀ (m : Bool) (x : Bool × Bool) (c' d' : Bool), chain (fun i => -Z.1 + clock ρ t (j :: l) i) l c' d' (sight ρ hρ t v (j :: l) ⟨remove m d Z u.1, remove_deep m d _ u.2⟩) (Function.update B j x) =
        chain (fun i => -Y.1 + clock ρ t l i) l c' d' (F m x) B := fun m x c' d' => by
      rw [tail, chain_update _ l h1]
      refine congrArg (fun V => chain _ l c' d' V B) (funext fun B' => ?_)
      show ⟪v, (runs ρ hρ t l (Function.update B' j x) (press (hρ j) (t j) (Function.update B' j x j).1 (Function.update B' j x j).2 _)).1⟫_ℂ = _
      rw [runs_update l h1, Function.update_self]
      rfl
    have s0 : -Z.1 + clock ρ t (j :: l) j = -Z.1 + t j * Complex.I := by rw [clock, if_pos rfl]
    set s : ℂ := -Z.1 + t j * Complex.I with hs
    -- the first instant
    have first : ∀ m, sight ρ hρ t v l ⟨remove m d Y (press (hρ j) (t j) (B j).1 (B j).2 u).1, remove_deep m d _ (press (hρ j) (t j) (B j).1 (B j).2 u).2⟩ =
        (s / (s ^ 2 - 1)) • ((s + 1) • F m (B j) - F (B j).2 ((B j).1, m) - F (B j).1 (m, (B j).2)) := fun m => by
      have e : (⟨remove m d Y (press (hρ j) (t j) (B j).1 (B j).2 u).1, remove_deep m d _ (press (hρ j) (t j) (B j).1 (B j).2 u).2⟩ : Deep (1 / 2)) = (s / (s ^ 2 - 1)) • ((s + 1) • press (hρ j) (t j) (B j).1 (B j).2 ⟨remove m d Z u.1, remove_deep m d _ u.2⟩
          + (-1 : ℂ) • press (hρ j) (t j) (B j).1 m ⟨remove (B j).2 d Z u.1, remove_deep _ d _ u.2⟩ + (-1 : ℂ) • press (hρ j) (t j) m (B j).2 ⟨remove (B j).1 d Z u.1, remove_deep _ d _ u.2⟩) := Subtype.ext (by
        have := press_remove (hρ j) (t j) (B j).1 (B j).2 m d Y u (s := s) (by rw [hs, ZY'])
        rw [← ZY] at this
        refine this.trans ?_
        show _ = (s / (s ^ 2 - 1)) • ((s + 1) • (press (hρ j) (t j) (B j).1 (B j).2 ⟨remove m d Z u.1, remove_deep m d _ u.2⟩).1
          + (-1 : ℂ) • (press (hρ j) (t j) (B j).1 m ⟨remove (B j).2 d Z u.1, remove_deep _ d _ u.2⟩).1 + (-1 : ℂ) • (press (hρ j) (t j) m (B j).2 ⟨remove (B j).1 d Z u.1, remove_deep _ d _ u.2⟩).1)
        module)
      rw [e, sight_smul, sight_add, sight_add, sight_smul, sight_smul, sight_smul]
      show _ = (s / (s ^ 2 - 1)) • ((s + 1) • sight ρ hρ t v l _ - sight ρ hρ t v l _ - sight ρ hρ t v l _)
      module
    show ⟪v, remove c d y (runs ρ hρ t l B (press (hρ j) (t j) (B j).1 (B j).2 u)).1⟫_ℂ = _
    rw [ih h2 c d y (press (hρ j) (t j) (B j).1 (B j).2 u) B]
    have own : ∀ m c' d', chain (fun i => -Z.1 + clock ρ t (j :: l) i) l c' d' (sight ρ hρ t v (j :: l) ⟨remove m d Z u.1, remove_deep m d _ u.2⟩) B = chain (fun i => -Y.1 + clock ρ t l i) l c' d' (F m (B j)) B := fun m c' d' => by
      have := step m (B j) c' d'
      rwa [Function.update_eq_self] at this
    have right : ∀ m, chain (fun i => -Z.1 + clock ρ t (j :: l) i) (j :: l) (!m) (!c) (sight ρ hρ t v (j :: l) ⟨remove m d Z u.1, remove_deep m d _ u.2⟩) B =
        ∑ e, ((s * (s - 1) / (s ^ 2 - 1) * if (!m) = e then 1 else 0) * chain (fun i => -Y.1 + clock ρ t l i) l e (!c) (F m (B j)) B + s / (s ^ 2 - 1) * ((if (B j).1 = e then chain (fun i => -Y.1 + clock ρ t l i) l e (!c) (F m (!m, (B j).2)) B else 0)
          + if (B j).2 = e then chain (fun i => -Y.1 + clock ρ t l i) l e (!c) (F m ((B j).1, !m)) B else 0)) := fun m => by
      simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, site_apply, swap_apply, s0, step, own]
    have ihs : ∀ m, chain (fun i => -(past hρ l y).1 + clock ρ t l i) l (!m) (!c) (sight ρ hρ t v l ⟨remove m d (past hρ l y) (press (hρ j) (t j) (B j).1 (B j).2 u).1, remove_deep m d _ (press (hρ j) (t j) (B j).1 (B j).2 u).2⟩) B =
        s / (s ^ 2 - 1) * ((s + 1) * chain (fun i => -Y.1 + clock ρ t l i) l (!m) (!c) (F m (B j)) B - chain (fun i => -Y.1 + clock ρ t l i) l (!m) (!c) (F (B j).2 ((B j).1, m)) B - chain (fun i => -Y.1 + clock ρ t l i) l (!m) (!c) (F (B j).1 (m, (B j).2)) B) := fun m => by
      rw [first m]
      simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rfl
    refine Eq.trans ?_ (Finset.sum_congr rfl fun m _ => congrArg (Trains.sign c * Trains.sign m * ·) (right m)).symm
    simp only [ihs, Fintype.sum_bool]
    rcases B j with ⟨a, b⟩
    cases a <;> cases b <;> cases c <;> simp [Trains.sign] <;> ring

/-- A rule that acts on the choices of the entries can be used before or after the waves are carried over. -/
theorem element_through (Φ : Module.End ℂ (Sheet n)) (f : Script → Sheet n) (v : Word Place) (x : Acts) (B : Row n) : element (fun s => Φ (f s) B) v x = Φ (fun B' => element (fun s => f s B') v x) B := by
  have e : (fun B' => element (fun s => f s B') v x) = ∑ s ∈ (expand v x).support, expand v x s • f s := by
    funext B'
    rw [element, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    rfl
  rw [e, map_sum, Finset.sum_apply, element, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul]; rfl

/-- Combinations of waves to the right of one are damped states. -/
theorem within_deep {x : Acts} (h : x ∈ within {z | 1 < z.re}) : (state x : Waves) ∈ Deep (1 / 2) := by
  refine within_every (p := fun x => (state x : Waves) ∈ Deep (1 / 2)) ?_ (fun x y hx hy => ?_) (fun k x hx => ?_) (fun w hw => word_deep w hw) h <;> beta_reduce
  · rw [map_zero]; exact zero_mem (Deep (1 / 2))
  · rw [map_add]; exact (Deep (1 / 2)).add_mem hx hy
  · rw [map_smul]; exact (Deep (1 / 2)).smul_mem k hx

/-- What the product sees of a script. -/
noncomputable def numbers (ρ : Fin n → ℝ) (hρ : ∀ j, 1 < ρ j) (t : Fin n → ℝ) (l : List (Fin n)) (s : Script) : Sheet n := look l (clock ρ t l) (view ρ hρ t l ⟨empty, empty_deep _⟩) s

/-- **The product between any two states with waves.** All its matrix elements come from its mean values in empty space. -/
theorem between (l : List (Fin n)) (nd : l.Nodup) (v : Word Place) : ∀ (x : Acts) (hx : x ∈ within {z | 1 < z.re}) (B : Row n),
    ⟪into (state (word v)), into (runs ρ hρ t l B ⟨state x, within_deep hx⟩).1⟫_ℂ = element (fun s => numbers ρ hρ t l s B) (carried (ahead (total ρ l) (total_nonneg hρ l)) v) x := by
  simp only [into.inner_map_map]
  induction v with
  | nil =>
    intro x hx B
    have : ∃ m : (state x : Waves) ∈ Deep (1 / 2), view ρ hρ t l ⟨state x, m⟩ = fun B => element (fun s => numbers ρ hρ t l s B) [] x := by
      refine within_every (p := fun x => ∃ m : (state x : Waves) ∈ Deep (1 / 2), view ρ hρ t l ⟨state x, m⟩ = fun B => element (fun s => numbers ρ hρ t l s B) [] x) ?_ (fun x y hx hy => ?_) (fun k x hx => ?_) (fun w hw => ?_) hx <;> beta_reduce
      · refine ⟨within_deep (zero_mem _), funext fun B => ?_⟩
        rw [element_zero]
        have : (⟨state 0, within_deep (zero_mem _)⟩ : Deep (1 / 2)) = 0 := Subtype.ext (map_zero state)
        rw [this]
        show ⟪empty, (runs ρ hρ t l B 0).1⟫_ℂ = 0
        rw [map_zero]
        exact inner_zero_right _
      · obtain ⟨mx, ex⟩ := hx
        obtain ⟨my, ey⟩ := hy
        refine ⟨by rw [map_add]; exact (Deep (1 / 2)).add_mem mx my, ?_⟩
        refine (congrArg (view ρ hρ t l) (Subtype.ext (map_add state x y) : _ = (⟨state x, mx⟩ : Deep (1 / 2)) + ⟨state y, my⟩)).trans ?_
        rw [view_add, ex, ey]
        exact funext fun B => (element_add _ _ _ _).symm
      · obtain ⟨mx, ex⟩ := hx
        refine ⟨by rw [map_smul]; exact (Deep (1 / 2)).smul_mem k mx, ?_⟩
        refine (congrArg (view ρ hρ t l) (Subtype.ext (map_smul state k x) : _ = k • (⟨state x, mx⟩ : Deep (1 / 2)))).trans ?_
        rw [view_smul, ex]
        exact funext fun B => (element_smul _ _ _ _).symm
      · refine ⟨word_deep w hw, ?_⟩
        rw [products l nd w hw]
        exact funext fun B => (element_nil (fun s => numbers ρ hρ t l s B) w).symm
    obtain ⟨_, e⟩ := this
    exact congrFun e B
  | cons p v ih =>
    intro x hx B
    obtain ⟨⟨y, c⟩, d⟩ := p
    have wave : state (word (((y, c), d) :: v)) = create c d y (state (word v)) := by rw [← put_word]; rfl
    rw [wave]
    refine (adjoint c d y _ _).trans ?_
    rw [runs_remove _ l nd]
    show _ = element _ (((past hρ l y, c), d) :: carried (ahead (total ρ l) (total_nonneg hρ l)) v) x
    rw [element_cons]
    refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
    have pb : (past hρ l y.bar).1 = conj (past hρ l y).1 := by
      show conj y.1 + ((total ρ l : ℝ) : ℂ) = conj (y.1 + ((total ρ l : ℝ) : ℂ))
      rw [map_add, Complex.conj_ofReal]
    have sheet : sight ρ hρ t (state (word v)) l ⟨remove m d (past hρ l y.bar) (state x), remove_deep m d _ (within_deep hx)⟩ = fun B' => element (fun s => numbers ρ hρ t l s B') (carried (ahead (total ρ l) (total_nonneg hρ l)) v) (wipe m d (conj (past hρ l y).1) x) := funext fun B' => by
      rw [← ih _ (wipe_within _ hx m d) B', ← pb]
      rfl
    rw [sheet, ← element_through, pb]
    rfl

#print axioms press_remove
#print axioms total_nonneg
#print axioms sight_add
#print axioms sight_smul
#print axioms runs_remove
#print axioms element_through
#print axioms within_deep
#print axioms between
end Twosided
