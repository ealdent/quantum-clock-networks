import Vacant
import Twosided

/- **Every observable draws on every stretch of time.** The entries of the metric at the instants are weighted and added up. If the weights leave out a stretch of time, however short, and the sum is an operator with an adjoint, then it is a number. -/
namespace Everytime
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Handing Trains Presses Carry Twosided Plans Strip Vacant
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- The metric of flat space at one instant. -/
def level : Sheet 1 := fun B => if (B 0).1 = (B 0).2 then 1 else 0

/-- **The metric at one instant between waves** is given by the rule for one instant. -/
theorem single (t : ℝ) (x : Bool × Bool) (v w : Word Place) (hv : ∀ l ∈ v, 2 < l.1.1.1.re) (hw : ∀ l ∈ w, 1 < l.1.1.1.re) :
    metric t x.1 x.2 (made v fun l hl => by linarith [hv l hl]) (made w hw) = element (fun s => look [0] (times fun _ : Fin 1 => t) level s fun _ => x) v (word w) := by
  let r : ℝ := 5 / 4
  have hr : 1 < r := by norm_num [r]
  let ρ : Fin 1 → ℝ := fun _ => r
  have hρ : ∀ j, 1 < ρ j := fun _ => hr
  let τ : Fin 1 → ℝ := fun _ => t
  let v' : Word Place := v.map fun l => ((if h : 1 / 2 < (l.1.1.1 - (r : ℂ)).re then ⟨_, h⟩ else l.1.1, l.1.2), l.2)
  have back : Shift.carried (ahead (total ρ [0]) (total_nonneg hρ [0])) v' = v := by
    rw [Shift.carried, List.map_map]
    refine (List.map_congr_left fun l hl => ?_).trans (List.map_id _)
    have h : 1 / 2 < (l.1.1.1 - (r : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]
      have := hv l hl
      norm_num [r]
      linarith
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    simp only [Function.comp_apply, dif_pos h, id]
    show l.1.1.1 - r + ((total ρ [0] : ℝ) : ℂ) = _
    simp [total, ρ]
  have b := between (ρ := ρ) (hρ := hρ) (t := τ) [0] (List.nodup_singleton 0) v' (word w) (word_within hw) fun _ => x
  rw [back, into.inner_map_map] at b
  have vac : view ρ hρ τ [0] ⟨empty, empty_deep _⟩ = level := funext fun B => by
    show ⟪empty, (press hr t (B 0).1 (B 0).2 ⟨empty, empty_deep _⟩).1⟫_ℂ = _
    have e : slide (ahead r (by linarith)) empty = empty := move_vac _
    rw [press_inner]
    have : (⟨slide (ahead r (by linarith)) empty, slid hr empty⟩ : Deep (1 / 2)) = ⟨empty, empty_deep _⟩ := Subtype.ext e
    rw [this, metric]
    simp only [feel_empty, Fintype.sum_bool, level]
    have o : ⟪empty, empty⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, empty_length]; norm_num
    rcases B 0 with ⟨a, b⟩
    cases a <;> cases b <;> simp [o]
  have clocks : clock ρ τ [0] = times fun _ : Fin 1 => t := funext fun i => by
    rw [clock, if_pos (Subsingleton.elim i 0)]
    rfl
  have left : (⟨slide (ahead r (by linarith)) (state (word v')), slid hr _⟩ : Deep (1 / 2)) = made v fun l hl => by linarith [hv l hl] := Subtype.ext (by
    show state (shift _ (word v')) = state (word v)
    rw [shift_word, ← back]
    congr 3
    refine Subtype.ext ?_
    show ((r : ℝ) : ℂ) = ((total ρ [0] : ℝ) : ℂ)
    simp [total, ρ])
  simp only [numbers, vac, clocks] at b
  rw [← b]
  refine Eq.trans ?_ (press_inner hr t x.1 x.2 (state (word v')) (made w hw)).symm
  rw [left]

variable {g : Bool × Bool → ℝ → ℂ} {p q : ℝ}

/-- Weights for one instant only. -/
def pick (g : Bool × Bool → ℝ → ℂ) : ∀ n, (Fin n → ℝ) → Row n → ℂ
  | 0, _, _ => 0
  | 1, t, B => g (B 0) (t 0)
  | _ + 2, _, _ => 0

/-- The mean values for one instant. -/
def levels : ∀ n, (Fin n → ℝ) → Row n → ℂ
  | 0, _, _ => 1
  | 1, _, B => level B
  | _ + 2, _, _ => 1

theorem constant_measurable (n : ℕ) : Measurable fun (s : ℝ) (_ : Fin n) => s := measurable_pi_lambda _ fun _ => measurable_id

/-- **An average of the metric over instants** as a plan. -/
noncomputable def alone (hg : ∀ x, Integrable (g x)) (gap : ∀ x, ∀ t ∈ Ioo p q, g x t = 0) : Plan p q where
  μ n := Measure.map (fun s _ => s) volume
  G := pick g
  V := levels
  order n := List.finRange n
  nodup n := List.nodup_finRange n
  int n B := by
    match n, B with
    | 0, _ => exact integrable_zero _ _ _
    | 1, B =>
      have m : Measurable fun t : Fin 1 → ℝ => t 0 := measurable_pi_apply 0
      have e : Measure.map (fun t : Fin 1 → ℝ => t 0) (Measure.map (fun s _ => s) volume) = (volume : Measure ℝ) := by
        rw [Measure.map_map m (constant_measurable 1)]
        exact Measure.map_id
      exact Integrable.comp_measurable (f := fun t : Fin 1 → ℝ => t 0) (g := g (B 0)) (by rw [e]; exact hg _) m
    | _ + 2, _ => exact integrable_zero _ _ _
  seen n B := by
    match n, B with
    | 0, _ => exact measurable_const
    | 1, _ => exact measurable_const
    | _ + 2, _ => exact measurable_const
  limit _ := 1
  under n t B := by
    match n, t, B with
    | 0, _, _ => simp [levels]
    | 1, _, B =>
      show ‖level B‖ ≤ 1
      rw [level]
      split_ifs <;> simp
    | _ + 2, _, _ => simp [levels]
  gap n t := by
    match n, t with
    | 0, _ => exact fun _ => rfl
    | 1, t =>
      rintro ⟨j, hj⟩
      rw [Subsingleton.elim j 0] at hj
      exact funext fun B => gap _ _ hj
    | _ + 2, _ => exact fun _ => rfl
  tame k := summable_of_ne_finset_zero (s := {1}) fun n hn => by
    match n with
    | 0 => simp [pick]
    | 1 => simp at hn
    | _ + 2 => simp [pick]

/-- The weighted sum at one instant. -/
noncomputable def moment (g : Bool × Bool → ℝ → ℂ) (t : ℝ) (s : Script) : ℂ := ∑ x, g x t * look [0] (times fun _ : Fin 1 => t) level s fun _ => x

theorem moment_part (s : Script) (t : ℝ) : ∑ B : Row 1, pick g 1 (fun _ => t) B * look (List.finRange 1) (times fun _ => t) (levels 1 fun _ => t) s B = moment g t s :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Bool × Bool)) _ _ fun B => by
    have : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) (Bool × Bool)) B) = B := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [this]
    rfl

variable (hg : ∀ x, Integrable (g x)) (gap : ∀ x, ∀ t ∈ Ioo p q, g x t = 0)

include hg gap in
theorem moment_integrable (s : Script) (h : ∀ l ∈ s, l.1.1 ∈ holes (1 / 8) p q) : Integrable fun t => moment g t s := by
  obtain ⟨r, r0, safe⟩ := safe_script s h
  have a : Integrable (fun t : Fin 1 → ℝ => ∑ B, pick g 1 t B * look (List.finRange 1) (times t) (levels 1 t) s B) (Measure.map (fun s _ => s) volume) :=
    (small_integrable (A := alone hg gap) 1 _).mono' (inner_measurable (A := alone hg gap) 1 s) (Eventually.of_forall (inner_small (A := alone hg gap) r0 safe 1))
  exact (a.comp_measurable (constant_measurable 1)).congr (Eventually.of_forall fun t => moment_part s t)

theorem alone_value (s : Script) : value (alone hg gap) s = ∫ t, moment g t s := by
  rw [value, tsum_eq_single 1 fun n hn => ?_]
  · rw [part]
    refine (integral_map (constant_measurable 1).aemeasurable (inner_measurable (A := alone hg gap) 1 s)).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun t => moment_part s t)
  · rw [part]
    have : ∀ t B, (alone hg gap).G n t B = 0 := fun t B => by
      match n, t, B with
      | 0, _, _ => rfl
      | 1, _, _ => exact absurd rfl hn
      | _ + 2, _, _ => rfl
    simp [this]

theorem element_integral {f : ℝ → Script → ℂ} (h : ∀ s, Integrable fun t => f t s) (v : Word Place) (x : Acts) : element (fun s => ∫ t, f t s) v x = ∫ t, element (f t) v x := by
  simp only [element, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  rw [integral_finset_sum _ fun s _ => (h s).const_mul _]
  exact Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm

theorem element_sum {ι : Type*} (S : Finset ι) (k : ι → ℂ) (f : ι → Script → ℂ) (v : Word Place) (x : Acts) : element (fun s => ∑ i ∈ S, k i * f i s) v x = ∑ i ∈ S, k i * element (f i) v x := by
  simp only [element, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The matrix elements of the average. -/
theorem alone_element (v w : Word Place) (hv : ∀ l ∈ v, 2 < l.1.1.1.re) (hw : ∀ l ∈ w, 2 < l.1.1.1.re) :
    element (value (alone hg gap)) v (word w) = ∫ t, ∑ x, g x t * metric t x.1 x.2 (made v fun l hl => by linarith [hv l hl]) (made w fun l hl => by linarith [hw l hl]) := by
  classical
  let H := holes (1 / 8) p q
  have hv' : ∀ l ∈ v, -conj l.1.1.1 ∈ H := fun l hl => Or.inl (by
    rw [Complex.neg_re, Complex.conj_re, abs_neg]
    linarith [hv l hl, le_abs_self l.1.1.1.re])
  have hw' : (word w : Acts) ∈ within H := word_within fun l hl => Or.inl (by linarith [hw l hl, le_abs_self l.1.1.1.re])
  let f : ℝ → Script → ℂ := fun t s => if ∀ l ∈ s, l.1.1 ∈ H then moment g t s else 0
  have fi : ∀ s, Integrable fun t => f t s := fun s => by
    by_cases h : ∀ l ∈ s, l.1.1 ∈ H
    · simpa only [f, if_pos h] using moment_integrable hg gap s h
    · simp only [f, if_neg h]
      exact integrable_zero _ _ _
  rw [element_same (g := fun s => ∫ t, f t s) v hv' hw' fun s hs => ?_, element_integral fi]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [element_same (g := moment g t) v hv' hw' fun s hs => if_pos hs]
    refine (element_sum Finset.univ (fun x => g x t) (fun x s => look [0] (times fun _ : Fin 1 => t) level s fun _ => x) v (word w)).trans ?_
    exact Finset.sum_congr rfl fun x _ => congrArg _ (single t x v w hv fun l hl => by linarith [hw l hl]).symm
  · rw [alone_value]
    exact integral_congr_ae (Eventually.of_forall fun t => (if_pos hs).symm)

include hg gap in
/-- **No average of the metric leaves out a stretch of time.** The entries of the metric at the instants get integrable weights `g`, which are zero between `p` and `q`. If the average is an operator with an adjoint, then it is a number: the average of the metric of flat space. -/
theorem average (pq : p < q) (T T' : Deep (1 / 2) → Space) (pair : ∀ v u, ⟪T' v, into u.1⟫_ℂ = ⟪into v.1, T u⟫_ℂ)
    (h : ∀ v u : Deep (1 / 2), ⟪into v.1, T u⟫_ℂ = ∫ t, ∑ x, g x t * metric t x.1 x.2 v u) (u : Deep (1 / 2)) : T u = (∫ t, (g (true, true) t + g (false, false) t)) • into u.1 := by
  rw [number pq (alone hg gap) 2 T T' pair (fun v w hv hw rv rw' => ?_) u, alone_value]
  · congr 2
    funext t
    simp [moment, look, level, Fintype.sum_prod_type]
  · rw [h, alone_element hg gap v w rv rw']

/-- **With real weights nothing else is needed**: then the operator is its own adjoint. -/
theorem real_average {f : Bool × Bool → ℝ → ℝ} (hf : ∀ x, Integrable (f x)) (hgap : ∀ x, ∀ t ∈ Ioo p q, f x t = 0) (pq : p < q) (T : Deep (1 / 2) → Space)
    (h : ∀ v u : Deep (1 / 2), ⟪into v.1, T u⟫_ℂ = ∫ t, ∑ x, (f x t : ℂ) * metric t x.1 x.2 v u) (u : Deep (1 / 2)) : T u = ((∫ t, (f (true, true) t + f (false, false) t) : ℝ) : ℂ) • into u.1 := by
  have pair : ∀ v u, ⟪T v, into u.1⟫_ℂ = ⟪into v.1, T u⟫_ℂ := fun v u => by
    rw [← inner_conj_symm, h, h, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, metric_conj, metric_symm]
  rw [average (g := fun x t => (f x t : ℂ)) (fun x => (hf x).ofReal) (fun x t ht => (congrArg Complex.ofReal (hgap x t ht)).trans Complex.ofReal_zero) pq T T pair h u]
  exact congrArg (· • into u.1) ((integral_congr_ae (Eventually.of_forall fun t => (Complex.ofReal_add _ _).symm)).trans (integral_ofReal (𝕜 := ℂ)))

#print axioms single
#print axioms constant_measurable
#print axioms moment_part
#print axioms moment_integrable
#print axioms alone_value
#print axioms element_integral
#print axioms element_sum
#print axioms alone_element
#print axioms average
#print axioms real_average
end Everytime
