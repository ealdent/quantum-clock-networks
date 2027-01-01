import Fieldstates
import Anysizes
import Populated
import Uneventful

/- **Closed universes with a size, matter, and infinitely many waves of light that act on the matter in a general way.** The equation is the one of `Wholeworld.Universe`. The energy of the matter is `g + e`. The waves act on the matter by any quantities `A k`, for which the sum of the squares of the `‖A k‖` is finite. The masses act by `μ a d`. There is one condition: `g` and `d` commute with `e` and with all `A k`. So the part of the matter that feels the masses and the part that acts on the light may both be as general as one likes, but they do not act on each other directly. Then for every wanted largest size and every small enough mass there is such a universe (`there_are`). If no state of the matter is left alone both by `g` and by `d`, the matter changes from mark to mark of the size.

How it is done: `Fieldstates.there_is` gives a state `ψ` of the matter and the light with one exact energy. All quantities of the matter that commute with `e` and all `A k` lead from `ψ` to states with the same exact energy. These states form a space with finitely many dimensions (`orbit`). `g` and `d` act inside of it, and `Anysizes.there_are` gives a universe in which this space is the content.

Not claimed: that the light changes. In these states the light and the part `e` of the matter together have the one exact energy `E` at every level of the size. What changes is only what `g` and `d` act on.

Also not claimed: that there are such states if the same quantity of the matter feels the masses and acts on the light in a general way. The energy of the size is negative and the energy of the light is positive, so both can grow together while their sum stays the same. This proof gives no bound for that case, and it is open whether a state of length one always exists. -/
namespace Filledstates
open ContinuousLinearMap Stored Waveclocks Truecounts Atomlight Openfield Openlight Anyrest Wholeworld Fieldstates
open Sizelife (push Closed largest)
open Onedipole (Apart)
open Exactmarks (Differs)
open Bodycourse (own)
open scoped InnerProductSpace

section orbit
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The quantities of the matter that the light does not touch.** They commute with `e` and with all `A k` and their adjoints. -/
def aside (e : W →L[ℂ] W) (A : κ → W →L[ℂ] W) : Submodule ℂ (W →L[ℂ] W) where
  carrier := {x | x * e = e * x ∧ ∀ k, x * A k = A k * x ∧ x * adjoint (A k) = adjoint (A k) * x}
  add_mem' {x y} a b := ⟨by rw [add_mul, mul_add, a.1, b.1], fun k => ⟨by rw [add_mul, mul_add, (a.2 k).1, (b.2 k).1], by rw [add_mul, mul_add, (a.2 k).2, (b.2 k).2]⟩⟩
  zero_mem' := ⟨by rw [zero_mul, mul_zero], fun k => ⟨by rw [zero_mul, mul_zero], by rw [zero_mul, mul_zero]⟩⟩
  smul_mem' c x a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], fun k => ⟨by rw [smul_mul_assoc, mul_smul_comm, (a.2 k).1], by rw [smul_mul_assoc, mul_smul_comm, (a.2 k).2]⟩⟩

omit [Countable κ] in
theorem aside_mul {e : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {x y : W →L[ℂ] W} (a : x ∈ aside e A) (b : y ∈ aside e A) : x * y ∈ aside e A :=
  ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], fun k => ⟨by rw [mul_assoc, (b.2 k).1, ← mul_assoc, (a.2 k).1, mul_assoc], by rw [mul_assoc, (b.2 k).2, ← mul_assoc, (a.2 k).2, mul_assoc]⟩⟩

omit [Countable κ] in
theorem aside_one (e : W →L[ℂ] W) (A : κ → W →L[ℂ] W) : 1 ∈ aside e A := ⟨by rw [one_mul, mul_one], fun k => ⟨by rw [one_mul, mul_one], by rw [one_mul, mul_one]⟩⟩

omit [Countable κ] in
/-- For a quantity with real values it is enough to commute with the `A k` themselves. -/
theorem aside_of {e : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {x : W →L[ℂ] W} (self : adjoint x = x) (he : x * e = e * x) (hA : ∀ k, x * A k = A k * x) : x ∈ aside e A := ⟨he, fun k => ⟨hA k, by
  have := congrArg adjoint (hA k)
  rw [← star_eq_adjoint, ← star_eq_adjoint, star_mul, star_mul, star_eq_adjoint, star_eq_adjoint, self] at this
  exact this.symm⟩⟩

/-- **A quantity that the light does not touch keeps the exact energy.** -/
theorem keeps {f : κ → ℝ} {e : W →L[ℂ] W} {A : κ → W →L[ℂ] W} (hA : Summable fun k => ‖A k‖ ^ 2) {E : ℝ} {ψ : Field κ W} (ex : Exact f e A E ψ) {x : W →L[ℂ] W} (hx : x ∈ aside e A) : Exact f e A E (beside x ψ) := fun q => by
  have a : acts A (beside x ψ) q = x (acts A ψ q) := by
    rw [acts, acts, x.map_tsum ((into_adds A ψ q).add (out_adds hA (size_all ψ) q))]
    refine tsum_congr fun k => ?_
    have c1 : ∀ v, x (A k v) = A k (x v) := fun v => congrArg (fun B : W →L[ℂ] W => B v) (hx.2 k).1
    have c2 : ∀ v, x (adjoint (A k) v) = adjoint (A k) (x v) := fun v => congrArg (fun B : W →L[ℂ] W => B v) (hx.2 k).2
    rw [beside_at, beside_at, map_add, map_smul, map_smul, c1, c2]
  have c : x (e (ψ q)) = e (x (ψ q)) := congrArg (fun B : W →L[ℂ] W => B (ψ q)) hx.1
  have k := congrArg x (ex q)
  rw [map_add, map_add, map_smul, map_smul, c, ← a] at k
  rw [beside_at]
  exact k

/-- What a quantity of the matter makes of the state `ψ`. -/
noncomputable def applied (ψ : Field κ W) : (W →L[ℂ] W) →ₗ[ℂ] Field κ W where
  toFun x := beside x ψ
  map_add' x y := by rw [beside_add, ContinuousLinearMap.add_apply]
  map_smul' c x := by rw [beside_smul]; rfl

/-- **All states that come from `ψ` by quantities that the light does not touch.** -/
noncomputable def orbit (e : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (ψ : Field κ W) : Submodule ℂ (Field κ W) := (aside e A).map (applied ψ)

omit [Countable κ] in
theorem orbit_stays {e : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {ψ : Field κ W} {x : W →L[ℂ] W} (hx : x ∈ aside e A) {v : Field κ W} (hv : v ∈ orbit e A ψ) : beside x v ∈ orbit e A ψ := by
  obtain ⟨y, hy, rfl⟩ := hv
  exact ⟨x * y, aside_mul hx hy, congrArg (fun B : Field κ W →L[ℂ] Field κ W => B ψ) (Populated.beside_mul x y)⟩

omit [Countable κ] in
theorem orbit_start (e : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (ψ : Field κ W) : ψ ∈ orbit e A ψ := ⟨1, aside_one e A, congrArg (fun B : Field κ W →L[ℂ] Field κ W => B ψ) Uneventful.beside_one⟩

/-- A quantity of the matter, seen in a space of states that it does not leave. -/
noncomputable def inside (V : Submodule ℂ (Field κ W)) (x : W →L[ℂ] W) (hx : ∀ v ∈ V, beside x v ∈ V) : V →L[ℂ] V := ((beside x).comp V.subtypeL).codRestrict V fun v => hx v v.2

omit [Countable κ] [CompleteSpace W] in
theorem inside_at (V : Submodule ℂ (Field κ W)) (x : W →L[ℂ] W) (hx : ∀ v ∈ V, beside x v ∈ V) (v : V) : (inside V x hx v : Field κ W) = beside x v := rfl

omit [Countable κ] in
theorem inside_self (V : Submodule ℂ (Field κ W)) [CompleteSpace V] {x : W →L[ℂ] W} (hx : ∀ v ∈ V, beside x v ∈ V) (self : adjoint x = x) : adjoint (inside V x hx) = inside V x hx := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v w => ?_).symm
  show ⟪beside x (v : Field κ W), (w : Field κ W)⟫_ℂ = ⟪(v : Field κ W), beside x (w : Field κ W)⟫_ℂ
  rw [← adjoint_inner_right, beside_star, self]

omit [Countable κ] [CompleteSpace W] in
/-- If no state of the matter is left alone both by `g` and by `d`, this is also true for the matter together with the light. -/
theorem inside_apart (V : Submodule ℂ (Field κ W)) {g d : W →L[ℂ] W} (hg : ∀ v ∈ V, beside g v ∈ V) (hd : ∀ v ∈ V, beside d v ∈ V) (apart : Apart g d) : Apart (inside V g hg) (inside V d hd) := fun v one ⟨a, ha⟩ ⟨b, hb⟩ => by
  have some : ∃ q, (v : Field κ W) q ≠ 0 := by
    by_contra none
    push_neg at none
    have z : (v : Field κ W) = 0 := same fun q => by rw [none q, at_zero]
    have : ‖(v : Field κ W)‖ = 1 := one
    rw [z, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨q, hq⟩ := some
  have ga : g ((v : Field κ W) q) = a • (v : Field κ W) q := by
    have k := congrArg (fun w : V => (w : Field κ W) q) ha
    simp only [inside_at, beside_at, Submodule.coe_smul, at_smul] at k
    exact k
  have db : d ((v : Field κ W) q) = b • (v : Field κ W) q := by
    have k := congrArg (fun w : V => (w : Field κ W) q) hb
    simp only [inside_at, beside_at, Submodule.coe_smul, at_smul] at k
    exact k
  have n0 : ‖(v : Field κ W) q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  refine apart (((‖(v : Field κ W) q‖⁻¹ : ℝ) : ℂ) • (v : Field κ W) q) ?_ ⟨a, by rw [map_smul, ga, smul_comm]⟩ ⟨b, by rw [map_smul, db, smul_comm]⟩
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]

omit [Countable κ] [CompleteSpace W] in
/-- If the states change inside of the smaller space, they change in the whole space. -/
theorem differs_out (V : Submodule ℂ (Field κ W)) {N : ℝ} {J : ℕ} {φ : ℕ → V} {y : ℝ} (h : Differs N J φ y) : Differs N J (fun n => (φ n : Field κ W)) y := by
  obtain ⟨b, hb, lt⟩ := h
  refine ⟨b, hb, lt.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have l : ∀ b, Wavedial.left N J (fun n => (φ n : Field κ W)) b = ((Wavedial.left N J φ b : V) : Field κ W) := fun b => by
    rw [Wavedial.left, Wavedial.left, Submodule.coe_sum]
    rfl
  rw [l, l]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  exact (own ((Wavedial.left N J φ b : V) : Field κ W) - own ((Wavedial.left N J φ 0 : V) : Field κ W)).le_opNorm (w : Field κ W)

end orbit

section universe_
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [Countable κ] in
/-- **From a closed universe with the content `V` to the universe with matter and light.** All states in `V` have the exact energy `E` of light and matter without `g`. The radiation that does nothing else has the energy `c`. -/
theorem closed_filled {f : κ → ℝ} {g e d : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {E c μ : ℝ} (V : Submodule ℂ (Field κ W)) (hg : ∀ v ∈ V, beside g v ∈ V) (hd : ∀ v ∈ V, beside d v ∈ V) (ex : ∀ v ∈ V, Exact f e A E v) {φ : ℕ → V} (cl : Closed (c + E) μ (inside V g hg) (inside V d hd) φ)
    {R : ℝ → W ≃ₗᵢ[ℂ] W} (hR : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm ((g + e) w + (c : ℂ) • w)) t) : Universe f R A μ d fun n => (φ n : Field κ W) where
  one := cl.one
  zero n q t := by
    refine ((Anyroom.turn_moves (energy f q) t).smul (hR ((φ n : Field κ W) q) t)).congr_deriv ?_
    have z := congrArg (fun w : V => (w : Field κ W) q) (cl.zero n)
    have s : ∀ (χ : ℕ → V) n, ((Sizedial.size χ n : V) : Field κ W) = Sizedial.size (fun n => (χ n : Field κ W)) n := fun χ n => rfl
    have p : ∀ (χ : ℕ → V) n, ((push χ n : V) : Field κ W) = push (fun n => (χ n : Field κ W)) n := fun χ n => rfl
    have ss : ((Sizedial.size (Sizedial.size φ) n : V) : Field κ W) = Sizedial.size (Sizedial.size fun n => (φ n : Field κ W)) n := rfl
    have pp : ((push (push φ) n : V) : Field κ W) = push (push fun n => (φ n : Field κ W)) n := rfl
    have z' : -(((1 / 2 : ℂ) • (push (push fun n => (φ n : Field κ W)) n + Sizedial.size (Sizedial.size fun n => (φ n : Field κ W)) n)) q) + ((c + E : ℝ) : ℂ) • (φ n : Field κ W) q + g ((φ n : Field κ W) q) + (μ : ℂ) • d (Sizedial.size (fun n => (φ n : Field κ W)) n q) = 0 := by
      simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul, inside_at, pp, ss, s, Submodule.coe_zero, at_zero] at z
      rw [at_add, at_add, at_add, at_smul, at_smul, beside_at, beside_at, ← neg_one_smul ℂ, at_smul, neg_one_smul] at z
      exact z
    have a := ex _ (φ n).2 q
    have k : acts A (φ n : Field κ W) q + (μ : ℂ) • d (Sizedial.size (fun n => (φ n : Field κ W)) n q) - ((1 / 2 : ℂ) • (push (push fun n => (φ n : Field κ W)) n + Sizedial.size (Sizedial.size fun n => (φ n : Field κ W)) n)) q = -((energy f q : ℂ) • (φ n : Field κ W) q + ((g + e) ((φ n : Field κ W) q) + (c : ℂ) • (φ n : Field κ W) q)) := by
      rw [ContinuousLinearMap.add_apply, ← sub_eq_zero]
      have b : ((c + E : ℝ) : ℂ) • (φ n : Field κ W) q = (c : ℂ) • (φ n : Field κ W) q + (E : ℂ) • (φ n : Field κ W) q := by rw [Complex.ofReal_add, add_smul]
      rw [b, ← a] at z'
      rw [← z']
      abel
    rw [k]
    simp only [map_neg, map_add, map_smul]
    module

/-- **There are closed universes with a size, matter and infinitely many waves that act on the matter with their true strength.** The matter has finitely many independent states. The waves have positive frequencies, and only finitely many lie below each bound. The `A k` are any quantities of the matter with a finite sum of the squares of the `‖A k‖`. The energy of the matter is `g + e`, and the masses act by `μ a d`. The quantities `g` and `d` commute with `e` and with all `A k`; they need not commute with each other.

Choose any pattern `q₀` of quanta, any number `M > 0` for the largest size in units of the Compton wavelength, and an error `δ`. Then the light and the part `e` of the matter have an exact energy `E` near the energy of `q₀`. For every small enough mass `μ` there are a number `c`, the energy of some radiation that does nothing else, and a state `Φ`, such that the following is true.
* `Φ` solves the equation without time, with the law `R` of the matter for the energy `g + e + c`.
* The largest size that belongs to the energy `c + E` of all radiation is `M / μ`, up to `δ / μ`.
* The mean square of the size is finite. In units of the Compton wavelength `G` bounds it for all these masses together. So `Wholeworld.world_time` applies, and its errors go to zero with `μ`.
* If no state of the matter is left alone both by `g` and by `d`, then the matter changes: with `J` marks for half a round, two answers of the size leave it in states that differ by more than `y / (2 J)`, where `y` and `J₀` do not depend on `μ`. The square of the length of each such state is the chance of its answer, and `1 / (2 J)` is the size of a typical chance, so this is a change that does not fade if `J` grows. -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) {A : κ → W →L[ℂ] W} (hA : Summable fun k => ‖A k‖ ^ 2)
    {g e d : W →L[ℂ] W} (sg : adjoint g = g) (se : adjoint e = e) (sd : adjoint d = d) (ge : g * e = e * g) (de : d * e = e * d) (gA : ∀ k, g * A k = A k * g) (dA : ∀ k, d * A k = A k * d) (q₀ : κ →₀ ℕ) {M δ : ℝ} (M0 : 0 < M) (δ0 : 0 < δ) :
    ∃ (E μ₀ G y : ℝ) (J₀ : ℕ), |E - energy f q₀| ≤ ‖e‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q₀ : ℝ) + 1)) ∧ 0 < μ₀ ∧ 0 < G ∧ 0 < y ∧ ∀ μ, 0 < μ → μ ≤ μ₀ →
      ∃ (c : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (Φ : ℕ → Field κ W) (T : ℝ), Goes R ∧ (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm ((g + e) w + (c : ℂ) • w)) t) ∧
        Universe f R A μ d Φ ∧ |μ * largest (c + E) - M| ≤ δ ∧ HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖Φ n‖ ^ 2) T ∧ (μ / √2) ^ 2 * T ≤ G ^ 2 ∧
        (Apart g d → ∀ J : ℕ, J₀ ≤ J → (J : ℝ) ≤ c + E - 1 / 2 → Differs (c + E - 1 / 2) J Φ y) := by
  obtain ⟨E, ψ, one, ex, near, -⟩ := Fieldstates.there_is (f := f) se hA pos few_ q₀
  have ag := aside_of sg ge gA
  have ad := aside_of sd de dA
  set V := orbit e A ψ with hV
  haveI : FiniteDimensional ℂ V := by rw [hV, orbit]; infer_instance
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  haveI : Nontrivial V := ⟨⟨⟨ψ, orbit_start e A ψ⟩, 0, fun z => by
    have z' : ψ = 0 := congrArg Subtype.val z
    rw [z', norm_zero] at one
    exact zero_ne_one one⟩⟩
  have hg : ∀ v ∈ V, beside g v ∈ V := fun v hv => orbit_stays ag hv
  have hd : ∀ v ∈ V, beside d v ∈ V := fun v hv => orbit_stays ad hv
  have all : ∀ v ∈ V, Exact f e A E v := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := hv
    exact keeps hA ex hx
  obtain ⟨μ₀, G, y, J₀, μ00, G0, y0, go⟩ := Anysizes.there_are (inside_self V hg sg) (inside_self V hd sd) M0 δ0
  refine ⟨E, μ₀, G, y, J₀, near, μ00, G0, y0, fun μ μ0 le => ?_⟩
  obtain ⟨r, φ, T, cl, big, mean, bound, change⟩ := go μ μ0 le
  have shift : r - E + E = r := sub_add_cancel r E
  have self : adjoint (g + e + ((r - E : ℝ) : ℂ) • (1 : W →L[ℂ] W)) = g + e + ((r - E : ℝ) : ℂ) • (1 : W →L[ℂ] W) := by
    rw [map_add, map_add, sg, se, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal]
    congr 2
    exact adjoint_id
  obtain ⟨R, cont, group, hR⟩ := Atomintime.has_law self
  have hR' : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm ((g + e) w + ((r - E : ℝ) : ℂ) • w)) t := hR
  refine ⟨r - E, R, fun n => (φ n : Field κ W), T, ⟨fun w => (R 0).injective (by rw [← group, add_zero]), group, cont⟩, hR', closed_filled V hg hd all (by rwa [shift]) hR', by rwa [shift], mean, bound, fun apart J hJ le => ?_⟩
  rw [shift] at le ⊢
  exact differs_out V (change (inside_apart V hg hd apart) J hJ le)

end universe_

#print axioms aside_mul
#print axioms aside_one
#print axioms aside_of
#print axioms keeps
#print axioms orbit_stays
#print axioms orbit_start
#print axioms inside_at
#print axioms inside_self
#print axioms inside_apart
#print axioms differs_out
#print axioms closed_filled
#print axioms there_are
end Filledstates
