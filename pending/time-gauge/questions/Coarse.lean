import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Module

/- Real clocks have coarse readings. The question whether the clock reads `r` is then any operator `e r` on the clock, for instance one that is answered with yes by many states of the clock, or only with some
   chance. When does such a clock fix the history of the rest? -/
namespace Coarse
open TensorProduct

variable {F R C S : Type*} [Field F] [AddCommGroup C] [Module F C] [AddCommGroup S] [Module F S]

/-- Nothing in the clock is left alone by all readings: an operator on the clock that commutes with every reading is a number. -/
def Whole (e : R → C →ₗ[F] C) : Prop := ∀ p : C →ₗ[F] C, (∀ r, p ∘ₗ e r = e r ∘ₗ p) → ∃ z : F, p = z • LinearMap.id

/-- The part of a joint state that belongs to one state of a basis of the rest. -/
noncomputable def slice (l : S →ₗ[F] F) : C ⊗[F] S →ₗ[F] C := (TensorProduct.rid F C).toLinearMap ∘ₗ TensorProduct.map LinearMap.id l

theorem slice_tmul (l : S →ₗ[F] F) (c : C) (s : S) : slice l (c ⊗ₜ s) = l s • c := by simp [slice]

theorem slice_map (l : S →ₗ[F] F) (p : C →ₗ[F] C) (t : C ⊗[F] S) : slice l (TensorProduct.map p LinearMap.id t) = p (slice l t) := by
  induction t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c s => rw [TensorProduct.map_tmul, slice_tmul, slice_tmul, map_smul]; rfl

/-- A joint state is known from its slices. -/
theorem slices {ι : Type*} (b : Module.Basis ι F S) {s t : C ⊗[F] S} (h : ∀ i, slice (b.coord i) s = slice (b.coord i) t) : s = t := by
  classical
  let q := TensorProduct.equivFinsuppOfBasisRight (M := C) b
  have key : ∀ t i, q t i = slice (b.coord i) t := fun t i => by
    induction t with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
    | tmul c s => rw [slice_tmul]; simp [q]
  exact q.injective (Finsupp.ext fun i => by rw [key, key, h])

/-- **Any clock with nothing left alone fixes the history.** A change of description that keeps every reading is one change of the rest, the same at all readings. The readings may be coarse and uncertain, and
    the clock may have any number of states. -/
theorem one_map {e : R → C →ₗ[F] C} (whole : Whole e) {W : C ⊗[F] S →ₗ[F] C ⊗[F] S} (keep : ∀ r t, W (TensorProduct.map (e r) LinearMap.id t) = TensorProduct.map (e r) LinearMap.id (W t)) :
    ∃ U : S →ₗ[F] S, W = TensorProduct.map LinearMap.id U := by
  classical
  by_cases C0 : ∀ c : C, c = 0
  · refine ⟨0, TensorProduct.ext' fun c s => ?_⟩
    rw [C0 c, zero_tmul, map_zero, map_zero]
  push_neg at C0
  obtain ⟨c₀, hc⟩ := C0
  let b := Module.Basis.ofVectorSpace F S
  -- Each slice of `W` is an operator on the clock that commutes with all readings.
  let p : S → _ → C →ₗ[F] C := fun s i => slice (b.coord i) ∘ₗ W ∘ₗ (TensorProduct.mk F C S).flip s
  have pc : ∀ s i r, p s i ∘ₗ e r = e r ∘ₗ p s i := fun s i r => LinearMap.ext fun c => by
    have := keep r (c ⊗ₜ s)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at this
    simp only [p, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [this, slice_map]
  choose z hz using fun s i => whole (p s i) (pc s i)
  have hz' : ∀ s i c, slice (b.coord i) (W (c ⊗ₜ s)) = z s i • c := fun s i c => LinearMap.congr_fun (hz s i) c
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton F C c₀) (LinearMap.ker_toSpanSingleton F C hc)
  have g1 : g c₀ = 1 := by simpa using LinearMap.congr_fun hg 1
  -- The change of the rest is read off at one state of the clock.
  let U : S →ₗ[F] S := TensorProduct.lift (LinearMap.lsmul F S ∘ₗ g) ∘ₗ W ∘ₗ TensorProduct.mk F C S c₀
  have coord : ∀ i t, b.coord i (TensorProduct.lift (LinearMap.lsmul F S ∘ₗ g) t) = g (slice (b.coord i) t) := fun i t => by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c s => rw [slice_tmul]; simp [mul_comm]
  refine ⟨U, TensorProduct.ext' fun c s => slices b fun i => ?_⟩
  rw [hz', TensorProduct.map_tmul, slice_tmul]
  simp only [U, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.id_apply]
  rw [coord, hz', map_smul, g1, smul_eq_mul, mul_one]

/-- **No interaction and one law.** Let `v` move the readings of the clock alone, and let the change `V` of the universe move them in the same way. Then `V` is `v` on the clock and one map `w` on the rest. -/
theorem law {e : R → C →ₗ[F] C} (whole : Whole e) {φ : R → R} {v : C ≃ₗ[F] C} (hv : ∀ r c, v (e r c) = e (φ r) (v c)) {V : C ⊗[F] S →ₗ[F] C ⊗[F] S}
    (hV : ∀ r t, V (TensorProduct.map (e r) LinearMap.id t) = TensorProduct.map (e (φ r)) LinearMap.id (V t)) : ∃ w : S →ₗ[F] S, V = TensorProduct.map v.toLinearMap w := by
  have back : ∀ t : C ⊗[F] S, TensorProduct.map v.toLinearMap LinearMap.id (TensorProduct.map v.symm.toLinearMap LinearMap.id t) = t := fun t => by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c s => simp
  have swap : ∀ r (t : C ⊗[F] S), TensorProduct.map v.symm.toLinearMap LinearMap.id (TensorProduct.map (e (φ r)) LinearMap.id t) = TensorProduct.map (e r) LinearMap.id (TensorProduct.map v.symm.toLinearMap LinearMap.id t) := fun r t => by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c s =>
      have : v.symm (e (φ r) c) = e r (v.symm c) := v.injective (by rw [v.apply_symm_apply, hv, v.apply_symm_apply])
      simp [this]
  obtain ⟨w, hw⟩ := one_map (W := TensorProduct.map v.symm.toLinearMap LinearMap.id ∘ₗ V) whole fun r t => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hV, swap]
  refine ⟨w, TensorProduct.ext' fun c s => ?_⟩
  rw [← back (V (c ⊗ₜ s)), ← LinearMap.comp_apply (TensorProduct.map v.symm.toLinearMap LinearMap.id) V, hw]
  simp

/-- **And only such a clock does.** If an operator `p` of the clock commutes with all readings, then doing `m` to the rest where `p` holds and nothing elsewhere is a change of description that keeps every reading. -/
theorem free {e : R → C →ₗ[F] C} {p : C →ₗ[F] C} (hp : ∀ r, p ∘ₗ e r = e r ∘ₗ p) (m : S →ₗ[F] S) :
    ∃ W : C ⊗[F] S →ₗ[F] C ⊗[F] S, (∀ r t, W (TensorProduct.map (e r) LinearMap.id t) = TensorProduct.map (e r) LinearMap.id (W t)) ∧ ∀ c s, W (c ⊗ₜ s) = p c ⊗ₜ m s + (c - p c) ⊗ₜ s := by
  let W : C ⊗[F] S →ₗ[F] C ⊗[F] S := TensorProduct.map p m + TensorProduct.map (LinearMap.id - p) LinearMap.id
  have hW : ∀ c s, W (c ⊗ₜ s) = p c ⊗ₜ m s + (c - p c) ⊗ₜ s := fun c s => by simp [W]
  refine ⟨W, fun r t => ?_, hW⟩
  have k : ∀ c, p (e r c) = e r (p c) := fun c => LinearMap.congr_fun (hp r) c
  induction t with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c s => simp only [TensorProduct.map_tmul, LinearMap.id_apply, hW, map_add, map_sub, k]

/-- A way to check this. Let the readings single out one state `c` of the clock, up to a number, and let no smaller part of the clock contain `c` and be closed under the readings. Then nothing is left alone. -/
theorem single {e : R → C →ₗ[F] C} {c : C} (one : ∀ p : C →ₗ[F] C, (∀ r, p ∘ₗ e r = e r ∘ₗ p) → ∃ z : F, p c = z • c) (reach : ∀ N : Submodule F C, c ∈ N → (∀ r, ∀ x ∈ N, e r x ∈ N) → N = ⊤) : Whole e := by
  intro p hp
  obtain ⟨z, hz⟩ := one p hp
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  have := reach (LinearMap.ker (p - z • LinearMap.id)) (by simp [hz]) fun r x hx => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
    have k : p (e r x) = e r (p x) := LinearMap.congr_fun (hp r) x
    rw [k, hx, map_smul]
  have h := this ▸ Submodule.mem_top (x := x)
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h

#print axioms slices
#print axioms one_map
#print axioms law
#print axioms free
#print axioms single
end Coarse
