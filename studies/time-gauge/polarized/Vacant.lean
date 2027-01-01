import Silent
import Handing

/- **The only observables of a stretch of time are numbers.** An operator is given whose matrix elements between waves are those of a plan that leaves out some stretch of time. Then the operator is a number, on all states on which it is defined. -/
namespace Vacant
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Cluster Plans Strip Silent Carry
open Trains (Script signs signs_real over)
open Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

variable {p q : ℝ}

theorem holes_open (p q : ℝ) : IsOpen (holes (1 / 8) p q) := by
  have a : Continuous fun y : ℂ => |y.re| := Complex.continuous_re.abs
  have b : Continuous fun y : ℂ => -y.im := Complex.continuous_im.neg
  exact (isOpen_lt continuous_const a).union ((isOpen_lt a continuous_const).union (isOpen_Ioo.preimage b))

/-- Through the gap one can go everywhere. -/
theorem holes_connected (pq : p < q) : IsPreconnected (holes (1 / 8) p q) := by
  let m : ℝ := -(p + q) / 2
  have mem : -m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have w : IsPreconnected {y : ℂ | -y.im ∈ Ioo p q} := by
    rw [show {z : ℂ | -z.im ∈ Ioo p q} = {z | -q < z.im} ∩ {z | z.im < -p} from Set.ext fun z => ⟨fun h => ⟨show -q < z.im by linarith [h.2], show z.im < -p by linarith [h.1]⟩, fun h => ⟨by linarith [show z.im < -p from h.2], by linarith [show -q < z.im from h.1]⟩⟩]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have r : IsPreconnected {y : ℂ | 1 + 1 / 8 < y.re} := (convex_halfSpace_re_gt _).isPreconnected
  have l : IsPreconnected {y : ℂ | y.re < -(1 + 1 / 8)} := (convex_halfSpace_re_lt _).isPreconnected
  have s : IsPreconnected {y : ℂ | |y.re| < 1 - 1 / 8} := by
    rw [show {y : ℂ | |y.re| < 1 - 1 / 8} = {y | -(1 - 1 / 8) < y.re} ∩ {y | y.re < 1 - 1 / 8} from Set.ext fun y => show |y.re| < 1 - 1 / 8 ↔ _ from abs_lt]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have one := w.union' (t := {y : ℂ | 1 + 1 / 8 < y.re}) ⟨⟨2, m⟩, mem, show (1 + 1 / 8 : ℝ) < 2 by norm_num⟩ r
  have two := one.union' (t := {y : ℂ | y.re < -(1 + 1 / 8)}) ⟨⟨-2, m⟩, Or.inl mem, show (-2 : ℝ) < -(1 + 1 / 8) by norm_num⟩ l
  have three := two.union' (t := {y : ℂ | |y.re| < 1 - 1 / 8}) ⟨⟨0, m⟩, Or.inl (Or.inl mem), show |(0 : ℝ)| < 1 - 1 / 8 by norm_num⟩ s
  refine three.subset_closure (fun y hy => ?_) fun y hy => subset_closure ?_
  · rcases hy with ((h | h) | h) | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (lt_of_lt_of_le h (le_abs_self _))
    · exact Or.inl (by have : y.re < -(1 + 1 / 8) := h; linarith [neg_abs_le y.re])
    · exact Or.inr (Or.inl h)
  · rcases hy with h | h | h
    · rcases lt_abs.mp h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (show y.re < -(1 + 1 / 8) by linarith))
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl h))

/-- All letters of a script stay away from the poles by some common distance. -/
theorem safe_script (w : Script) (h : ∀ l ∈ w, l.1.1 ∈ holes (1 / 8) p q) : ∃ r > 0, Safe p q r w := by
  induction w with
  | nil => exact ⟨1, one_pos, by simp [Safe]⟩
  | cons l w ih =>
    obtain ⟨r, r0, hr⟩ := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨s, s0, hs⟩ := room (η := 1 / 8) (p := p) (q := q) (δ := 0) (by norm_num) (y := l.1.1) (by simpa using h l List.mem_cons_self)
    refine ⟨min r s, lt_min r0 s0, fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · have := hs k.1.1 (mem_ball_self s0) 0 (by simp) t ht
      rw [zero_add] at this
      exact ⟨(min_le_right _ _).trans this.1, (min_le_right _ _).trans this.2⟩
    · have := hr k hk t ht
      exact ⟨(min_le_left _ _).trans this.1, (min_le_left _ _).trans this.2⟩

/-- **What a plan sees is smooth in each point.** -/
theorem value_one (A : Plan p q) (v w : Script) (hv : ∀ l ∈ v, l.1.1 ∈ holes (1 / 8) p q) (hw : ∀ l ∈ w, l.1.1 ∈ holes (1 / 8) p q) (c d : Bool) : DifferentiableOn ℂ (fun y => value A (v ++ ((y, c), d) :: w)) (holes (1 / 8) p q) := fun y hy => by
  obtain ⟨r, r0, hr⟩ := safe_script (p := p) (q := q) (v ++ w) fun l hl => (List.mem_append.mp hl).elim (hv l) (hw l)
  obtain ⟨s, s0, hs⟩ := room (η := 1 / 8) (p := p) (q := q) (δ := 0) (by norm_num) (y := y) (by simpa using hy)
  let still : Script → Path := fun w => w.map fun l => ((fun _ => l.1.1, l.1.2), l.2)
  have e : ∀ w u, Plans.along (still w) u = w := fun w u => by
    rw [Plans.along, List.map_map]
    exact List.map_id _
  let g : Path := still v ++ ((id, c), d) :: still w
  have eg : ∀ u, Plans.along g u = v ++ ((u, c), d) :: w := fun u => by
    have : Plans.along g u = Plans.along (still v) u ++ ((u, c), d) :: Plans.along (still w) u := by simp [Plans.along, g]
    rw [this, e, e]
  have := value_path (A := A) (g := g) (y := y) s0 (lt_min r0 s0) (fun l hl => ?_) fun u hu l hl t ht => ?_
  · simp only [eg] at this
    exact this.differentiableWithinAt
  · rcases List.mem_append.mp hl with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact differentiableOn_const _
    · rcases List.mem_cons.mp h with rfl | h
      · exact differentiableOn_id
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact differentiableOn_const _
  · rw [eg] at hl
    have other : l ∈ v ++ w → Clear (min r s) (l.1.1 + t * Complex.I) := fun h => ⟨(min_le_left _ _).trans (hr l h t ht).1, (min_le_left _ _).trans (hr l h t ht).2⟩
    rcases List.mem_append.mp hl with h | h
    · exact other (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · have := hs u hu 0 (by simp) t ht
        rw [zero_add] at this
        exact ⟨(min_le_right _ _).trans this.1, (min_le_right _ _).trans this.2⟩
      · exact other (List.mem_append_right _ h)

/-- **A constant stays a constant**: if a plan sees nothing of waves far to the right, then it sees nothing of waves at any points away from the poles. -/
theorem everywhere (pq : p < q) (A : Plan p q) {L : ℝ} {c : ℂ} (h : ∀ w : Script, (∀ l ∈ w, L < l.1.1.re) → value A w = c * even w) (v : Script) :
    ∀ w : Script, (∀ l ∈ v, l.1.1 ∈ holes (1 / 8) p q) → (∀ l ∈ w, max L (1 + 1 / 8) < l.1.1.re) → value A (v ++ w) = c * even (v ++ w) := by
  have far : ∀ {y : ℂ}, max L (1 + 1 / 8) < y.re → y ∈ holes (1 / 8) p q := fun {y} hy => Or.inl ((lt_of_le_of_lt (le_max_right _ _) hy).trans_le (le_abs_self _))
  induction v using List.reverseRecOn with
  | nil => exact fun w _ hw => h _ fun l hl => (le_max_left _ _).trans_lt (hw l hl)
  | append_singleton v l ih =>
    intro w hv hw
    obtain ⟨⟨y, a⟩, b⟩ := l
    have hv' : ∀ l ∈ v, l.1.1 ∈ holes (1 / 8) p q := fun l hl => hv l (List.mem_append_left _ hl)
    have hy : y ∈ holes (1 / 8) p q := hv ((y, a), b) (List.mem_append_right _ List.mem_cons_self)
    rw [List.append_assoc, List.singleton_append]
    have ev : ∀ z : ℂ, even (v ++ ((z, a), b) :: w) = even (v ++ ((y, a), b) :: w) := fun z => by simp [even]
    have s := (value_one A v w hv' (fun l hl => far (hw l hl)) a b).analyticOnNhd (holes_open p q)
    refine s.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := c * even (v ++ ((y, a), b) :: w))) (holes_connected pq) (z₀ := ((max L (1 + 1 / 8) + 1 : ℝ) : ℂ)) (far (by rw [Complex.ofReal_re]; linarith)) ?_ hy
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show max L (1 + 1 / 8) < ((max L (1 + 1 / 8) + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith)] with z hz
    show value A (v ++ ((z, a), b) :: w) = c * even (v ++ ((y, a), b) :: w)
    rw [← ev z]
    exact ih (((z, a), b) :: w) hv' fun l hl => (List.mem_cons.mp hl).elim (fun e => e ▸ hz) (hw l)

/-- The overlap of empty space with waves. -/
theorem product_vac_waves (w : Word Place) : ⟪empty, (state (word w) : Waves)⟫_ℂ = ends w := by
  show product (back vac) (state (word w)) = _
  rw [back_vac, product_vac, Entries.close, spread_word]

/-- To be told the overlaps with all waves far to the right is to be told the state. -/
theorem told {x y : Space} (L : ℝ) (h : ∀ w : Word Place, (∀ l ∈ w, L < l.1.1.1.re) → ⟪into (state (word w) : Waves), x⟫_ℂ = ⟪into (state (word w) : Waves), y⟫_ℂ) : x = y := by
  refine sub_eq_zero.mp (cluster one_pos (L + 1) fun z w hz near => ?_)
  rw [← inner_conj_symm, inner_sub_right, h w fun l hl => ?_, sub_self, map_zero]
  have := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (near l hl))).1
  rw [Complex.sub_re, Complex.ofReal_re] at this
  linarith

theorem over_over (w : Script) : over (over w) = w := by
  rw [over, over, List.map_map]
  refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
  simp

theorem signs_over (w : Script) : signs (over w) = signs w := by
  have e : ∀ c, Trains.sign (!c) = -Trains.sign c := fun c => by cases c <;> simp [Trains.sign]
  rw [signs, over, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  show Trains.sign (!l.2) * Trains.sign (!l.1.2) = _
  rw [e, e]
  ring

theorem signs_square (w : Script) : signs w * signs w = 1 := by
  induction w with
  | nil => simp [signs]
  | cons l w ih =>
    have e : ∀ c, Trains.sign c * Trains.sign c = 1 := fun c => by cases c <;> simp [Trains.sign]
    have : signs (l :: w) = Trains.sign l.1.2 * Trains.sign l.2 * signs w := by simp [signs]
    rw [this]
    linear_combination (Trains.sign l.1.2 * Trains.sign l.1.2 * Trains.sign l.2 * Trains.sign l.2) * ih + (Trains.sign l.1.2 * Trains.sign l.1.2) * e l.2 + e l.1.2

/-- A state with waves whose points lie to the right of one. -/
noncomputable def made (w : Word Place) (h : ∀ l ∈ w, 1 < l.1.1.1.re) : Deep (1 / 2) := ⟨state (word w), Handing.word_deep w h⟩

/-- **The only observables of a stretch of time are numbers.** Let `A` be a plan with instants outside of the stretch from `p` to `q`: numbers `n` of instants, entries of the metric, weights, infinitely many terms if one likes. Let `T` be an operator on damped states that has an adjoint `T'` there, and let its matrix elements between waves far to the right be those of the plan. Then `T` is the number that the plan gives in empty space. -/
theorem number (pq : p < q) (A : Plan p q) (R : ℝ) (T T' : Deep (1 / 2) → Space) (pair : ∀ v u, ⟪T' v, into u.1⟫_ℂ = ⟪into v.1, T u⟫_ℂ)
    (h : ∀ (v w : Word Place) (hv : ∀ l ∈ v, 1 < l.1.1.1.re) (hw : ∀ l ∈ w, 1 < l.1.1.1.re), (∀ l ∈ v, R < l.1.1.1.re) → (∀ l ∈ w, R < l.1.1.1.re) → ⟪into (made v hv).1, T (made w hw)⟫_ℂ = element (value A) v (word w)) (u : Deep (1 / 2)) :
    T u = value A [] • into u.1 := by
  let L := max R 2
  let c := value A []
  have L1 : ∀ {x : ℝ}, L < x → 1 < x := fun hx => by linarith [le_max_right R 2]
  have LR : ∀ {x : ℝ}, L < x → R < x := fun hx => (le_max_left R 2).trans_lt hx
  let e : Deep (1 / 2) := made [] (by simp)
  have e0 : e.1 = empty := rfl
  -- what is left of empty space
  have one : ∀ w : Word Place, (∀ l ∈ w, L < l.1.1.1.re) → ⟪T' e, into (state (word w) : Waves)⟫_ℂ = value A (plain w) := fun w hw => by
    rw [← element_nil (value A), ← h [] w (by simp) (fun l hl => L1 (hw l hl)) (by simp) fun l hl => LR (hw l hl)]
    exact pair e (made w fun l hl => L1 (hw l hl))
  have two : ∀ w : Word Place, (∀ l ∈ w, L < l.1.1.1.re) → ⟪T e, into (state (word w) : Waves)⟫_ℂ = value (adj A) (plain w) := fun w hw => by
    have a := h w [] (fun l hl => L1 (hw l hl)) (by simp) (fun l hl => LR (hw l hl)) (by simp)
    rw [show (word [] : Acts) = bare from rfl, element_bare, value_over, over_over, signs_over, ← mul_assoc, signs_square, one_mul] at a
    rw [← inner_conj_symm]
    exact (congrArg conj a).trans (Complex.conj_conj _)
  have left : T' e = conj c • into empty := silent pq A L (T' e) (T e) one two
  -- so the plan sees nothing of waves far to the right
  have far : ∀ w : Script, (∀ l ∈ w, L < l.1.1.re) → value A w = c * even w := fun w hw => by
    let w' : Word Place := lay 0 w
    have r : ∀ l ∈ w, 1 / 2 < (l.1.1 + 0).re := fun l hl => by rw [add_zero]; linarith [L1 (hw l hl)]
    have pl : plain w' = w := by
      rw [lay_plain r]
      refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
      simp
    have hw' : ∀ l ∈ w', L < l.1.1.1.re := fun l hl => by
      have : ((l.1.1.1, l.1.2), l.2) ∈ plain w' := List.mem_map_of_mem hl
      rw [pl] at this
      exact hw _ this
    rw [← pl, ← one w' hw', left, inner_smul_left, Complex.conj_conj, into.inner_map_map, even_plain]
    exact congrArg (c * ·) (product_vac_waves w')
  have all := fun w hw => everywhere pq A far w [] hw (by simp)
  simp only [List.append_nil] at all
  -- the matrix elements
  have hole : ∀ {y : ℂ}, L < |y.re| → y ∈ holes (1 / 8) p q := fun hy => Or.inl (by linarith [le_max_right R 2])
  have grid : ∀ (v w : Word Place) (hv : ∀ l ∈ v, L < l.1.1.1.re) (hw : ∀ l ∈ w, L < l.1.1.1.re), ⟪into (state (word v) : Waves), T (made w fun l hl => L1 (hw l hl))⟫_ℂ = ⟪into (state (word v) : Waves), c • into (state (word w) : Waves)⟫_ℂ := fun v w hv hw => by
    have := h v w (fun l hl => L1 (hv l hl)) (fun l hl => L1 (hw l hl)) (fun l hl => LR (hv l hl)) fun l hl => LR (hw l hl)
    refine this.trans ?_
    rw [element_same (H := holes (1 / 8) p q) (g := fun s => c * even s) v (fun l hl => hole ?_) (word_within fun l hl => hole ((hw l hl).trans_le (le_abs_self _))) all, element_mul, element_even, inner_smul_right, into.inner_map_map]
    · rfl
    · rw [Complex.neg_re, Complex.conj_re, abs_neg]
      exact (hv l hl).trans_le (le_abs_self _)
  have onto : ∀ (w : Word Place) (hw : ∀ l ∈ w, L < l.1.1.1.re), T (made w fun l hl => L1 (hw l hl)) = c • into (state (word w) : Waves) := fun w hw => told L fun v hv => grid v w hv hw
  have back : ∀ (v : Word Place) (hv : ∀ l ∈ v, L < l.1.1.1.re), T' (made v fun l hl => L1 (hv l hl)) = conj c • into (state (word v) : Waves) := fun v hv => told L fun w hw => by
    have := pair (made v fun l hl => L1 (hv l hl)) (made w fun l hl => L1 (hw l hl))
    rw [onto w hw, inner_smul_right] at this
    rw [← inner_conj_symm]
    refine (congrArg conj this).trans ?_
    rw [map_mul, inner_conj_symm, inner_smul_right]
    rfl
  refine told L fun v hv => ?_
  have := pair (made v fun l hl => L1 (hv l hl)) u
  rw [back v hv, inner_smul_left, Complex.conj_conj] at this
  rw [inner_smul_right]
  exact this.symm

#print axioms holes_open
#print axioms holes_connected
#print axioms safe_script
#print axioms value_one
#print axioms everywhere
#print axioms product_vac_waves
#print axioms told
#print axioms over_over
#print axioms signs_over
#print axioms signs_square
#print axioms number
end Vacant
