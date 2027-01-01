import Latticegravity
import Gravitytime

/- **A space that is the same at all places is a history of gravity on a lattice whose places act on one another.**

The curvature of space and the momentum rules are those of `Latticegravity`: they are made from the differences between neighbours. So the force at a place depends on the metrics of its neighbours, and of theirs.

**What is proved.**
1. The central differences of all places add up to zero (`D_total`). So the curvature, added up over all places with one weight, does not change in first order when the metric at one place is changed, if the metric was the same at all places (`curv_total`, `weighted`).
2. In a space that is the same at all places the rule at each place is the one without curvature (`even_rule`), and the momentum rules are true (`even_push`).
3. The force at a place in such a space, with a lapse that is one function of the metric at each place, is the force without curvature (`force`).
4. So if one place without curvature moves as Hamilton's function says, the lattice on which all places do so moves as the equations of gravity on the lattice say (`even_moves`).

`Allrules` gives solutions, and the theorem on time for them.

**What this does not show.** Nothing is said about a space that is not the same at all places. -/
namespace Evenspace
open scoped InnerProductSpace
open Set Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anygoes Strongweak Placegravity Gravitytime Latticegravity

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Gravity on a lattice -/

/-- **The equations of general relativity on a lattice**: the curvature of space and the momentum rules are made from central differences between neighbours, as in `Latticegravity`. The order of the factors and the content are taken over from `w`. -/
noncomputable def lattice [DecidableEq X] (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) : World X W := { w with R := fun x q => curv go ε q x, β := fun z q => beta go ε z q }

theorem lattice_good [Fintype X] [DecidableEq X] {w : World X W} {n : ℕ} (o : w.Good n) (go : Fin 3 → X ≃ X) (ε : ℝ) : (lattice w go ε).Good n :=
  { o with R := fun x => curv_smooth go ε x, β := fun z i => (beta_smooth go ε z i).contDiffOn }

/-! ### Differences add up to zero -/

section sums
variable [Fintype X]

/-- **The central differences of all places add up to zero.** -/
theorem D_total (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (f : X → ℝ) : ∑ x, D go ε c f x = 0 := by
  simp only [D]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Equiv.sum_comp (go c) f, Equiv.sum_comp (go c).symm f, sub_self, zero_div]

omit [Fintype X] in
theorem D_moves (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) {f : ℝ → X → ℝ} {f' : X → ℝ} {t : ℝ} (h : ∀ y, HasDerivAt (fun t => f t y) (f' y) t) (x : X) : HasDerivAt (fun t => D go ε c (f t) x) (D go ε c f' x) t :=
  ((h _).sub (h _)).div_const _

/-- The slope of a function of the heavy variables along a line. -/
theorem line {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {q : ι → ℝ} (d : DifferentiableAt ℝ F q) (v : ι → ℝ) : HasDerivAt (fun t : ℝ => F (q + t • v)) (fderiv ℝ F q v) 0 := by
  have l : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have d' : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact d.hasFDerivAt
  exact d'.comp_hasDerivAt (0 : ℝ) l

/-- What is smooth where space has a positive metric has a slope there. -/
theorem has_slope {F : (X × Pair → ℝ) → ℝ} (s : ContDiffOn ℝ 1 F (U X)) {q : X × Pair → ℝ} (hq : q ∈ U X) : DifferentiableAt ℝ F q :=
  (s.contDiffAt (U_open.mem_nhds hq)).differentiableAt le_rfl

/-- The slope of a Christoffel symbol in the direction `v`. -/
noncomputable def chris' (go : Fin 3 → X ≃ X) (ε : ℝ) (q v : X × Pair → ℝ) (x : X) (c a b : Fin 3) : ℝ := fderiv ℝ (fun q => chris go ε q x c a b) q v

/-- The slope of the Ricci tensor in the direction `v`, at a metric that is the same at all places. -/
noncomputable def ricci' (go : Fin 3 → X ≃ X) (ε : ℝ) (q v : X × Pair → ℝ) (x : X) (a b : Fin 3) : ℝ :=
  ∑ c, (D go ε c (fun y => chris' go ε q v y c a b) x - D go ε b (fun y => chris' go ε q v y c a c) x)

variable (go : Fin 3 → X ≃ X) (ε : ℝ) {q : X × Pair → ℝ} (hq : q ∈ U X) (same : ∀ y z, met q y = met q z) (v : X × Pair → ℝ)
include hq same

theorem ricci_moves (x : X) (a b : Fin 3) : HasDerivAt (fun t : ℝ => ricci go ε (q + t • v) x a b) (ricci' go ε q v x a b) 0 := by
  have g : ∀ y c a b, HasDerivAt (fun t : ℝ => chris go ε (q + t • v) y c a b) (chris' go ε q v y c a b) 0 := fun y c a b => line (has_slope (chris_smooth go ε y c a b) hq) v
  have z : ∀ y c a b, chris go ε (q + (0 : ℝ) • v) y c a b = 0 := fun y c a b => by rw [zero_smul, add_zero]; exact chris_blind go ε (fun _ _ => same _ _) y c a b
  have one := HasDerivAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ Finset.univ) => (D_moves go ε c (fun y => g y c a b) x).sub (D_moves go ε b (fun y => g y c a c) x)
  have two := HasDerivAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ Finset.univ) => HasDerivAt.fun_sum (u := Finset.univ) fun d (_ : d ∈ Finset.univ) => ((g x c c d).mul (g x d a b)).sub ((g x c b d).mul (g x d a c))
  refine (one.add two).congr_deriv ?_
  simp only [z, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
  rfl

theorem curv_moves (x : X) : HasDerivAt (fun t : ℝ => curv go ε (q + t • v) x) (∑ a, ∑ b, inv q x a b * ricci' go ε q v x a b) 0 := by
  have i : ∀ a b, HasDerivAt (fun t : ℝ => inv (q + t • v) x a b) (fderiv ℝ (fun q => inv q x a b) q v) 0 := fun a b => line (has_slope (inv_smooth x a b) hq) v
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => HasDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) => (i a b).mul (ricci_moves go ε hq same v x a b)).congr_deriv ?_
  simp only [zero_smul, add_zero, ricci_blind go ε (fun _ _ => same _ _), mul_zero, zero_add]

omit hq in
/-- **The curvature, added up over all places with the same weight, does not change in first order** if the metric is the same at all places. -/
theorem curv_total : ∑ x, ∑ a, ∑ b, inv q x a b * ricci' go ε q v x a b = 0 := by
  have t : ∀ a b, ∑ x, ricci' go ε q v x a b = 0 := fun a b => by
    simp only [ricci']
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c _ => by rw [Finset.sum_sub_distrib, D_total, D_total, sub_zero]
  rcases isEmpty_or_nonempty X with h | ⟨⟨z⟩⟩
  · exact Finset.sum_of_isEmpty _
  · have e : ∀ x a b, inv q x a b = inv q z a b := fun x a b => by rw [inv, inv, same x z]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum, t, mul_zero]

/-- The same with a weight that is the same at all places. -/
theorem weighted {k : X → ℝ → ℝ} {k' : X → ℝ} {k₀ : ℝ} (dk : ∀ x, HasDerivAt (k x) (k' x) 0) (e : ∀ x, k x 0 = k₀) : HasDerivAt (fun t : ℝ => ∑ x, k x t * curv go ε (q + t • v) x) 0 0 := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ Finset.univ) => (dk x).mul (curv_moves go ε hq same v x)).congr_deriv ?_
  have z : ∀ x, curv go ε (q + (0 : ℝ) • v) x = 0 := fun x => by rw [zero_smul, add_zero]; exact curv_same go ε same x
  simp only [z, mul_zero, zero_add, e]
  rw [← Finset.mul_sum, curv_total go ε same v, mul_zero]
end sums

/-! ### A space that is the same at all places -/

/-- The metric, or the momentum, that is `u` at every place. -/
def even (u : Pair → ℝ) : X × Pair → ℝ := fun i => u i.2

theorem met_even (u : Pair → ℝ) (x : X) : met (even u) x = sym u := rfl
theorem momat_even (v : Pair → ℝ) (x : X) : momat (even v) x = mom v := rfl
theorem even_in {u : Pair → ℝ} (h : Pos (sym u)) : (even u : X × Pair → ℝ) ∈ U X := fun _ => h

/-- **Hamilton's rule for a space without curvature**: `(1/√g) (tr (π g π g) - (tr π g)² / 2) + 2Λ √g`. -/
noncomputable def flatrule (Λ : ℝ) (v u : Pair → ℝ) : ℝ := form (sym u) (mom v) (mom v) + 2 * Λ * √(sym u).det

theorem rule_split (w : World X W) (p q : X × Pair → ℝ) (x : X) : w.rule p q x = flatrule w.Λ (fun P => p (x, P)) (fun P => q (x, P)) - √(met q x).det * w.R x q := by
  have a : sym (fun P => q (x, P)) = met q x := rfl
  have b : mom (fun P => p (x, P)) = momat p x := rfl
  rw [World.rule, flatrule, a, b, form]
  ring

section rule
variable [DecidableEq X]
/-- In a space that is the same at all places the rule at each place is the one without curvature. -/
theorem even_rule (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) (v u : Pair → ℝ) (x : X) : (lattice w go ε).rule (even v) (even u) x = flatrule w.Λ v u := by
  rw [rule_split]
  have : (lattice w go ε).R x (even u) = 0 := curv_same go ε (fun _ _ => rfl) x
  rw [this, mul_zero, sub_zero]
  rfl

end rule

section moves
/-- The metrics that are positive. -/
def good : Set (Pair → ℝ) := {u | Pos (sym u)}

theorem even_smooth [Fintype X] {m : WithTop ℕ∞} : ContDiff ℝ m (even : (Pair → ℝ) → X × Pair → ℝ) := contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.2

variable [Fintype X] [DecidableEq X]

/-- And the momentum rules hold. -/
theorem even_push (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) (v u : Pair → ℝ) (z : X × Fin 3) : (lattice w go ε).rule' (even v) (even u) z = 0 := by
  have : (lattice w go ε).rule' (even v) (even u) z = push go ε (even u) (even v) z.1 z.2 := (push_beta go ε (even u) (even v) z.1 z.2).symm
  rw [this, push_same go ε (fun _ _ => rfl)]
  simp only [met_even, momat_even, D_const, Finset.sum_const_zero, mul_zero]

theorem good_open : IsOpen good := by
  have e : good = (even : (Pair → ℝ) → Unit × Pair → ℝ) ⁻¹' U Unit := by
    ext u
    exact ⟨fun h _ => h, fun h => h ()⟩
  rw [e]
  exact U_open.preimage (even_smooth (m := 0)).continuous

theorem flatrule_smooth {m : WithTop ℕ∞} (Λ : ℝ) (v : Pair → ℝ) : ContDiffOn ℝ m (flatrule Λ v) good := by
  have s : ContDiffOn ℝ m (fun q : Unit × Pair → ℝ => form (met q ()) (mom v) (mom v) + 2 * Λ * √(met q ()).det) (U Unit) := (form_smooth () _ _).add (contDiffOn_const.mul (root_smooth ()))
  refine (s.comp (even_smooth (X := Unit)).contDiffOn fun u (h : Pos (sym u)) => even_in h).congr fun u _ => ?_
  rw [comp_apply, met_even, flatrule]

omit [Fintype X] [DecidableEq X] in
/-- The metric at one place while the metric at the place `x` is changed along a line. -/
theorem one_line (u : Pair → ℝ) (x y : X) (P : Pair) (t : ℝ) [DecidableEq X] : (fun P' => (even u + t • along (x, P) : X × Pair → ℝ) (y, P')) = if y = x then u + t • along P else u := by
  funext P'
  by_cases h : y = x
  · subst h
    simp [even, along, Pi.single_apply]
  · simp [even, along, h]

/-- The volume of a cell is a smooth function of the metric. -/
theorem scale_smooth {m : WithTop ℕ∞} : ContDiffOn ℝ m (fun u => √(sym u).det) good := by
  refine ((root_smooth (X := Unit) ()).comp (even_smooth (X := Unit)).contDiffOn fun u (h : Pos (sym u)) => even_in h).congr fun u _ => ?_
  rw [comp_apply, met_even]

/-- The force of a sum over the places of a function of the metric there and of the curvature with a weight: the curvature gives nothing if the metric is the same at all places. -/
theorem force_core (go : Fin 3 → X ≃ X) (ε : ℝ) {ψ κ : (Pair → ℝ) → ℝ} (sψ : ContDiffOn ℝ 1 ψ good) (sκ : ContDiffOn ℝ 1 κ good) {u : Pair → ℝ} (pos : Pos (sym u)) (x : X) (P : Pair) :
    hill (fun q : X × Pair → ℝ => 2 * (∑ y, ψ (fun P => q (y, P)) - ∑ y, κ (fun P => q (y, P)) * curv go ε q y)) (even u) (x, P) = 2 * hill ψ u P := by
  have sy : ∀ y : X, ContDiffOn ℝ 1 (fun q : X × Pair → ℝ => fun P => q (y, P)) (U X) := fun y => (contDiff_pi.mpr fun P => contDiff_apply ℝ ℝ (y, P)).contDiffOn
  have my : ∀ y : X, MapsTo (fun q : X × Pair → ℝ => fun P => q (y, P)) (U X) good := fun y q hq => hq y
  have s : ContDiffOn ℝ 1 (fun q : X × Pair → ℝ => 2 * (∑ y, ψ (fun P => q (y, P)) - ∑ y, κ (fun P => q (y, P)) * curv go ε q y)) (U X) :=
    contDiffOn_const.mul ((ContDiffOn.sum fun y _ => sψ.comp (sy y) (my y)).sub (ContDiffOn.sum fun y _ => (sκ.comp (sy y) (my y)).mul (curv_smooth go ε y)))
  have d := line (has_slope s (even_in (X := X) pos)) (along (x, P))
  refine d.unique ?_
  have at_line : ∀ {F : (Pair → ℝ) → ℝ}, ContDiffOn ℝ 1 F good → ∀ y, HasDerivAt (fun t : ℝ => F fun P' => (even u + t • along (x, P) : X × Pair → ℝ) (y, P')) (if y = x then hill F u P else 0) 0 := fun {F} sF y => by
    by_cases h : y = x
    · simp only [one_line, h, if_true]
      exact line ((sF.contDiffAt (good_open.mem_nhds pos)).differentiableAt le_rfl) (along P)
    · simp only [one_line, h, if_false]
      exact hasDerivAt_const _ _
  have one := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) => at_line sψ y
  have two := weighted go ε (even_in (X := X) pos) (fun _ _ => rfl) (along (x, P)) (fun y => at_line sκ y) (k₀ := κ u) fun y => by rw [zero_smul, add_zero]; rfl
  refine ((one.sub two).const_mul 2).congr_deriv ?_
  rw [Finset.sum_ite_eq' Finset.univ]
  simp

/-- **The force at a place** in a space that is the same at all places is the one without curvature. -/
theorem force (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) {ν : (Pair → ℝ) → ℝ} (sν : ContDiffOn ℝ 1 ν good) {u : Pair → ℝ} (pos : Pos (sym u)) (v : Pair → ℝ) (x : X) (P : Pair) :
    hill (ham ((lattice w go ε).law (fun x q => ν fun P => q (x, P)) fun _ _ => 0) (even v)) (even u) (x, P) = 2 * hill (fun u => ν u * flatrule w.Λ v u) u P := by
  rw [← force_core go ε (sν.mul (flatrule_smooth w.Λ v)) (sν.mul scale_smooth) pos x P]
  congr 1
  funext q
  have := gravity_ham (lattice w go ε) (fun x q => ν fun P => q (x, P)) (fun _ _ => 0) (even v) q
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at this
  have two : ∀ {a b : ℝ}, 1 / 2 * a = b → a = 2 * b := fun h => by rw [← h]; ring
  rw [two this, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rule_split, mul_sub, ← mul_assoc]
  rfl

/-- **A history of a space that is the same at all places is a history of gravity on the lattice.** Let `u` be the metric and `v` the momentum at every place, and let them move as Hamilton's function `ν · flatrule` of one place without curvature says. The lapse is `ν` of the metric at each place, and there is no shift. Then the whole lattice moves as the equations of Arnowitt, Deser and Misner with the curvature on the lattice say. The places act on one another here: the forces between them add up to zero. -/
theorem even_moves (w : World X W) (go : Fin 3 → X ≃ X) (ε : ℝ) {ν : (Pair → ℝ) → ℝ} (sν : ContDiffOn ℝ 1 ν good) {T : ℝ} {u v : ℝ → Pair → ℝ} (pos : ∀ s ∈ Icc 0 T, Pos (sym (u s)))
    (du : ∀ s ∈ Icc 0 T, ∀ P, HasDerivAt (fun s => u s P) (2 * ν (u s) * form (sym (u s)) (unit P) (mom (v s))) s)
    (dv : ∀ s ∈ Icc 0 T, ∀ P, HasDerivAt (fun s => v s P) (-hill (fun u => ν u * flatrule w.Λ (v s) u) (u s) P) s) :
    Motion ((lattice w go ε).law (fun x q => ν fun P => q (x, P)) fun _ _ => 0) T (fun s => even (u s)) fun s => even (v s) := by
  refine ⟨fun s hs i => (du s hs i.2).congr_deriv ?_, fun s hs i => (dv s hs i.2).congr_deriv ?_⟩
  · have e : ∀ y, speed (times ((lattice w go ε).laws y) fun q => 2 * both (fun x q => ν fun P => q (x, P)) (fun _ _ => 0) y q) (even (v s)) (even (u s)) i
        = if y = .inl i.1 then 2 * ν (u s) * form (sym (u s)) (unit i.2) (mom (v s)) else 0 := by
      rintro (x | z)
      · rw [speed_times, World.laws, place_speed]
        simp only [both, Sum.elim_inl, Sum.inl.injEq, add_zero, met_even, momat_even]
        by_cases h : x = i.1
        · subst h
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
      · rw [speed_times]
        simp [both]
    have t : speed ((lattice w go ε).law (fun x q => ν fun P => q (x, P)) fun _ _ => 0) (even (v s)) (even (u s)) i
        = ∑ y, speed (times ((lattice w go ε).laws y) fun q => 2 * both (fun x q => ν fun P => q (x, P)) (fun _ _ => 0) y q) (even (v s)) (even (u s)) i := by
      simp only [speed, World.law, total, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [t, Finset.sum_congr rfl fun y _ => e y, Finset.sum_ite_eq' Finset.univ]
    simp
  · rw [force w go ε sν (pos s hs) (v s) i.1 i.2]
    ring
end moves

#print axioms lattice_good
#print axioms D_total
#print axioms D_moves
#print axioms line
#print axioms has_slope
#print axioms ricci_moves
#print axioms curv_moves
#print axioms curv_total
#print axioms weighted
#print axioms met_even
#print axioms momat_even
#print axioms even_in
#print axioms rule_split
#print axioms even_rule
#print axioms even_smooth
#print axioms even_push
#print axioms good_open
#print axioms flatrule_smooth
#print axioms one_line
#print axioms scale_smooth
#print axioms force_core
#print axioms force
#print axioms even_moves
end Evenspace
