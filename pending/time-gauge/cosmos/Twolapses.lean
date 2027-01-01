import Anylapse
import Nojoint

/- **A state belongs to one lapse only, if neighbours on a lattice act on each other.**

In relativity a history can be cut into moments in many ways. The lapse says how fast one goes ahead at each place, and every lapse describes the same spacetime. In a theory with one equation for each place a state obeys the sum of these equations for every lapse. `Nojoint` shows that on a lattice whose neighbours act on each other as in relativity there are no such states. `Onelapse` needs only one equation, for one lapse. Here it is shown that one cannot have two.

**What is proved.**
1. If a state obeys the one equation for two lapses that do not depend on the variables, and there are two places, and the lapses are not multiples of each other, then it obeys the equations of both places (`both_places`).
2. So in the model of `Nojoint` with two places that act on each other with the factor `exp (4 a)`, zero is the only state that obeys the one equation for two such lapses (`one_lapse`). A lapse at one place only, or more at one place than at the other, is another theory with other states.

**What this does not show.** There are only two places. With more places two lapses give back only two combinations of the equations. If a state obeys the one equation for every lapse, it obeys the equation of every place, for any number of places (`Anylapse.lapse_all`), and then it is zero (`Nojoint.no_joint_gravity_weak`). Nothing is said about states that obey the second equation up to an error. Nothing is said about space without a smallest distance. -/
namespace Twolapses
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Historywave Anylaw Anylapse Strongweak

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- **The one equation for all places**, for a lapse `N` that does not depend on the variables: the sum over the places of the lapse times the equation of the place. -/
noncomputable def one (C : X → Law ι W) (N : X → ℝ) : Law ι W := total fun x => times (C x) fun _ => N x

/-- By how much the state `Ψ` misses the equation `L`, if one looks with the wave `f`. -/
noncomputable def miss (L : Law ι W) (K : ℝ) (Ψ : (ι → ℝ) → W) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) : W :=
  (∫ q, turn L K f f₁ f₂ q • Ψ q) - (2 * (K : ℂ)⁻¹) • ∫ q, f q • L.energy q (Ψ q)

/-- A state obeys an equation if it misses it by nothing. -/
theorem obeys_miss {L : Law ι W} {K : ℝ} {k : Set (ι → ℝ)} {Ψ : (ι → ℝ) → W} : Obeys L K k Ψ ↔ ∀ f f₁ f₂, Test k f f₁ f₂ → miss L K Ψ f f₁ f₂ = 0 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero.symm

/-- An equation times a fixed number. -/
theorem turn_fixed (L : Law ι W) (c K : ℝ) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) : turn (times L fun _ => c) K f f₁ f₂ q = (c : ℂ) * turn L K f f₁ f₂ q := by
  have h : ∀ i, hill (fun _ : ι → ℝ => c) q i = 0 := fun i => by simp [hill]
  have t : ∀ i j, twice (fun _ : ι → ℝ => c) q i j = 0 := fun i j => by simp [twice, hill]
  simp only [turn, times, h, t, mul_zero, Finset.sum_const_zero, add_zero, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- **What a state misses of the one equation** is the sum of the lapse times what it misses of the equation of each place. -/
theorem miss_one {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) (N : X → ℝ) (K : ℝ) {k : Set (ι → ℝ)} (kc : IsCompact k) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) :
    miss (one C N) K Ψ f f₁ f₂ = ∑ x, (N x : ℂ) • miss (C x) K Ψ f f₁ f₂ := by
  have i₁ : ∀ x, Integrable fun q => (N x : ℂ) • turn (C x) K f f₁ f₂ q • Ψ q := fun x =>
    (((Anytime.turn_cont (o x) K t).smul cΨ).integrable_of_hasCompactSupport (.intro kc fun q hq => by simp [Anytime.turn_out (C x) K t hq])).smul _
  have i₂ : ∀ x, Integrable fun q => (N x : ℂ) • f q • (C x).energy q (Ψ q) := fun x =>
    ((t.cont.smul ((o x).energy.continuous.clm_apply cΨ)).integrable_of_hasCompactSupport (.intro kc fun q hq => by simp [t.zero q hq])).smul _
  have l : ∀ q, turn (one C N) K f f₁ f₂ q • Ψ q = ∑ x, (N x : ℂ) • turn (C x) K f f₁ f₂ q • Ψ q := fun q => by
    rw [one, turn_total, Finset.sum_smul]
    exact Finset.sum_congr rfl fun x _ => by rw [turn_fixed, mul_smul]
  have r : ∀ q, f q • (one C N).energy q (Ψ q) = ∑ x, (N x : ℂ) • f q • (C x).energy q (Ψ q) := fun q => by
    show f q • (∑ x, N x • (C x).energy q) (Ψ q) = _
    rw [ContinuousLinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ContinuousLinearMap.smul_apply, ← Complex.coe_smul, smul_comm]
  simp only [miss, l, r]
  rw [integral_finset_sum _ fun x _ => i₁ x, integral_finset_sum _ fun x _ => i₂ x, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_smul, integral_smul, smul_sub, smul_comm (2 * (K : ℂ)⁻¹)]

/-- **Two lapses give back the equations of two places.** There are two places, `x` and `y`. If a state obeys the one equation for the lapse `N` and the one for the lapse `M`, and the lapses are not multiples of each other, it obeys the equation of each place. -/
theorem both_places {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) {x y : X} (xy : x ≠ y) (only : ∀ z, z = x ∨ z = y) {N M : X → ℝ} (differ : N x * M y ≠ N y * M x) {K : ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ)
    (first : Obeys (one C N) K k Ψ) (second : Obeys (one C M) K k Ψ) : Obeys (C x) K k Ψ ∧ Obeys (C y) K k Ψ := by
  classical
  have two : ∀ g : X → W, ∑ z, g z = g x + g y := fun g => by
    have : (Finset.univ : Finset X) = {x, y} := by ext z; simp [only z]
    rw [this, Finset.sum_pair xy]
  have d : ((N x * M y - N y * M x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr differ
  have key : ∀ f f₁ f₂, Test k f f₁ f₂ → miss (C x) K Ψ f f₁ f₂ = 0 ∧ miss (C y) K Ψ f f₁ f₂ = 0 := fun f f₁ f₂ t => by
    have a := obeys_miss.mp first f f₁ f₂ t
    have b := obeys_miss.mp second f f₁ f₂ t
    rw [miss_one o _ K kc cΨ t, two] at a b
    generalize miss (C x) K Ψ f f₁ f₂ = u at a b ⊢
    generalize miss (C y) K Ψ f f₁ f₂ = v at a b ⊢
    constructor
    · refine (smul_eq_zero.mp ?_).resolve_left d
      have : ((N x * M y - N y * M x : ℝ) : ℂ) • u = (M y : ℂ) • ((N x : ℂ) • u + (N y : ℂ) • v) - (N y : ℂ) • ((M x : ℂ) • u + (M y : ℂ) • v) := by push_cast; module
      rw [this, a, b, smul_zero, smul_zero, sub_zero]
    · refine (smul_eq_zero.mp ?_).resolve_left d
      have : ((N x * M y - N y * M x : ℝ) : ℂ) • v = (N x : ℂ) • ((M x : ℂ) • u + (M y : ℂ) • v) - (M x : ℂ) • ((N x : ℂ) • u + (N y : ℂ) • v) := by push_cast; module
      rw [this, a, b, smul_zero, smul_zero, sub_zero]
  exact ⟨obeys_miss.mpr fun f f₁ f₂ t => (key f f₁ f₂ t).1, obeys_miss.mpr fun f f₁ f₂ t => (key f f₁ f₂ t).2⟩

/-! ### The model of `Nojoint` -/

section model
variable [DecidableEq X]

/-- The equations of `Nojoint` are smooth if the potentials, the factor and the energies are. -/
theorem law_smooth {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {w : ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {n : ℕ} (sU : ∀ x, ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × ℝ => U x p.1 p.2) (sw : ContDiff ℝ (n + 3 : ℕ) w) (sE : ∀ x, ContDiff ℝ (n + 1 : ℕ) fun p : ℝ × ℝ => E x p.1 p.2) (x : X) :
    (Nojoint.law nb U w E x).Smooth n where
  metric i j := contDiff_const
  shift i := contDiff_const
  V := by
    have c : ∀ i : X × Fin 2, ContDiff ℝ (n + 3 : ℕ) fun q : X × Fin 2 → ℝ => q i := fun i => contDiff_apply ℝ ℝ i
    exact ((sU x).comp ((c (x, 0)).prodMk (c (x, 1)))).add ((sw.comp (c (x, 0))).mul (ContDiff.sum fun y _ => ((c (x, 1)).sub (c (y, 1))).pow 2))
  first i := by
    have m : ∀ i j, (fun p => Nojoint.metric x p i j) = fun _ => Nojoint.metric x 0 i j := fun i j => rfl
    have e : (fun q => (Nojoint.law nb U w E x).first q i) = fun _ => 0 := funext fun q => by simp [Nojoint.law, weak, m]
    rw [e]
    exact contDiff_const
  fade := by
    have e : (Nojoint.law nb U w E x).fade = fun _ => 0 := funext fun q => by simp [Nojoint.law, weak]
    rw [e]
    exact contDiff_const
  tail := by
    have m : ∀ i j, (fun p => Nojoint.metric x p i j) = fun _ => Nojoint.metric x 0 i j := fun i j => rfl
    have e : (Nojoint.law nb U w E x).tail = fun _ => 0 := funext fun q => by simp [Nojoint.law, weak, m]
    rw [e]
    exact contDiff_const
  energy := by
    have c : ∀ i : X × Fin 2, ContDiff ℝ (n + 1 : ℕ) fun q : X × Fin 2 → ℝ => q i := fun i => contDiff_apply ℝ ℝ i
    exact (sE x).comp ((c (x, 0)).prodMk (c (x, 1)))
  even q i j := by
    show Nojoint.metric x q i j = Nojoint.metric x q j i
    by_cases h : i = j
    · rw [h]
    · rw [Nojoint.metric, Nojoint.metric, if_neg h, if_neg (Ne.symm h)]

/-- **One lapse only.** There are two places, and they act on each other with the factor of relativity `exp (4 a)`. If a continuous state obeys the one equation for all places with the lapse `N` and also with the lapse `M`, and the lapses are not multiples of each other, the state is zero. -/
theorem one_lapse [CompleteSpace W] {nb : X → Finset X} {U : X → ℝ → ℝ → ℝ} {E : X → ℝ → ℝ → W →L[ℂ] W} {n : ℕ} (sU : ∀ x, ContDiff ℝ (n + 3 : ℕ) fun p : ℝ × ℝ => U x p.1 p.2) (sE : ∀ x, ContDiff ℝ (n + 1 : ℕ) fun p : ℝ × ℝ => E x p.1 p.2)
    {x y : X} (xy : x ≠ y) (only : ∀ z, z = x ∨ z = y) (hy : y ∈ nb x) (hx : x ∈ nb y) (comm : ∀ a f a' f' v, E x a f (E y a' f' v) = E y a' f' (E x a f v)) {N M : X → ℝ} (differ : N x * M y ≠ N y * M x) {K : ℝ} (K0 : K ≠ 0) {Ψ : (X × Fin 2 → ℝ) → W} (cΨ : Continuous Ψ)
    (first : ∀ k, IsCompact k → Obeys (one (Nojoint.law nb U (fun a => Real.exp (4 * a)) E) N) K k Ψ) (second : ∀ k, IsCompact k → Obeys (one (Nojoint.law nb U (fun a => Real.exp (4 * a)) E) M) K k Ψ) : Ψ = 0 := by
  have sw : ContDiff ℝ (n + 3 : ℕ) fun a : ℝ => Real.exp (4 * a) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have b := fun k kc => both_places (law_smooth sU sw sE) xy only differ kc cΨ (first k kc) (second k kc)
  exact funext fun q => Nojoint.no_joint_weak Nojoint.factor_injective xy hy hx isOpen_univ (fun _ _ _ _ => mem_univ _) K0 (fun z => (sU z).continuous) sw.continuous (fun z => (sE z).continuous) comm cΨ.continuousOn (fun k kc _ => (b k kc).1) (fun k kc _ => (b k kc).2) q (mem_univ q)

end model

#print axioms obeys_miss
#print axioms turn_fixed
#print axioms miss_one
#print axioms both_places
#print axioms law_smooth
#print axioms one_lapse
end Twolapses
