import Windowtime

/- **When no state of size and matter is left alone.** The energy between size and matter is `mat K X`: it acts on the places of the window by the matrix `K` and on the matter by `X`. Two cases are shown. In the first one the matter is anything, and `X` has a fixed value wherever `d` has one, for example `X = d` (`follows_apart`). In the second one the matter is an atom with two levels, `X` is anything, and `K` only leads from one place to other places (`atom_apart`). So there are closed universes in which size and atom act on each other and in which the light shows a time (`atom_size_time`). -/
namespace Windowapart
open ContinuousLinearMap
open scoped InnerProductSpace
open Waveclocks (Field beside)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip flip_at upper_at)
open Inlight (Evolves)
open Populated (sizes)
open Strongstate (later)
open Onedipole (Apart)
open Timeandchange
open Sizewindow Windowtime

universe u

section any
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {C : ℕ}

/-- **Every matter, if `X` has a fixed value wherever `d` has one.** If no state of the matter is left alone both by `h` and by `d`, then no state in the window is left alone both by the energy of the window and by `d`. This holds for each matrix `K`. -/
theorem follows_apart [CompleteSpace W] {h d X : W →L[ℂ] W} (self : adjoint h = h) (apart : Apart h d) (follows : ∀ c : ℂ, ∃ x : ℂ, ∀ q, d q = c • q → X q = x • q) (K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ) : Apart (whole h (mat K X)) (mat 1 d) := fun q one ⟨c, hc⟩ ⟨c', hc'⟩ => by
  obtain ⟨x, hx⟩ := follows c'
  have e1 : ∀ j, d (q j) = c' • q j := fun j => by
    have := congrArg (fun v : Win C W => v j) hc'
    simpa only [mat_one, PiLp.smul_apply] using this
  have e2 : ∀ j, h (q j) = (c - ((-2 * (j : ℕ) : ℝ) : ℂ)) • q j - ∑ j', (K j j' * x) • q j' := fun j => by
    have := congrArg (fun v : Win C W => v j) hc
    simp only [whole_at, mat_at, PiLp.smul_apply] at this
    have k : ∑ j', K j j' • X (q j') = ∑ j', (K j j' * x) • q j' := Finset.sum_congr rfl fun j' _ => by rw [hx _ (e1 j'), smul_smul]
    rw [k] at this
    rw [sub_smul, ← this]
    abel
  set S : Submodule ℂ W := Submodule.span ℂ (Set.range fun j => q j) with hS
  have inS : ∀ j, q j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  have dS : ∀ s ∈ S, d s = c' • s := fun s hs => by
    induction hs using Submodule.span_induction with
    | mem s hs => obtain ⟨j, rfl⟩ := hs; exact e1 j
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul a s _ hs => rw [map_smul, hs, smul_comm]
  have hhS : ∀ s ∈ S, (h : W →ₗ[ℂ] W) s ∈ S := fun s hs => by
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      show h (q j) ∈ S
      rw [e2]
      exact S.sub_mem (S.smul_mem _ (inS j)) (S.sum_mem fun j' _ => S.smul_mem _ (inS j'))
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul a s _ hs => rw [map_smul]; exact S.smul_mem _ hs
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
    by_contra none
    push_neg at none
    have : q = 0 := win_ext none
    rw [this, norm_zero] at one
    exact zero_ne_one one
  haveI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  haveI : Nontrivial S := ⟨⟨q j, inS j⟩, 0, fun e => hj (congrArg Subtype.val e)⟩
  have sy : (h : W →ₗ[ℂ] W).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp self
  have sy' := sy.restrict_invariant hhS
  let n : Fin (Module.finrank ℂ S) := ⟨0, Module.finrank_pos⟩
  have lev := sy'.apply_eigenvectorBasis rfl n
  set s := sy'.eigenvectorBasis rfl n with hs
  have s1 : ‖(s : W)‖ = 1 := (sy'.eigenvectorBasis rfl).orthonormal.1 n
  exact apart s s1 ⟨_, congrArg Subtype.val lev⟩ ⟨c', dS s s.2⟩

/-- The steps between neighbouring places of the window, up and down. -/
noncomputable def hops (C : ℕ) : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ := fun j j' => if (j : ℕ) = j' + 1 ∨ (j' : ℕ) = j + 1 then 1 else 0

theorem hops_star (β : ℝ) : ((β : ℂ) • hops C).conjTranspose = (β : ℂ) • hops C := by
  ext j j'
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, hops, hops]
  by_cases h : (j : ℕ) = j' + 1 ∨ (j' : ℕ) = j + 1
  · rw [if_pos h, if_pos h.symm]; simp
  · rw [if_neg h, if_neg fun k => h k.symm]; simp

theorem hops_leave (β : ℝ) (j : Fin (C + 1)) : ((β : ℂ) • hops C) j j = 0 := by
  rw [Matrix.smul_apply, hops, if_neg (by omega), smul_zero]

/-- **The energy `β` hops ⊗ `X` really changes the size.** It does not commute with the energy of the size, if there is more than one place, `β` is not zero and `X` is not zero. -/
theorem hops_change {β : ℝ} (β0 : β ≠ 0) (C1 : C ≠ 0) {X : W →L[ℂ] W} (X0 : X ≠ 0) : mat (places C) 1 ∘L mat ((β : ℂ) • hops C) X ≠ mat ((β : ℂ) • hops C) X ∘L mat (places C) 1 := fun e => by
  obtain ⟨q, hq⟩ : ∃ q, X q ≠ 0 := by
    by_contra none
    push_neg at none
    exact X0 (ContinuousLinearMap.ext none)
  set v : Win C W := WithLp.toLp 2 (Pi.single 0 q) with hv
  have v0 : v 0 = q := Pi.single_eq_same (M := fun _ : Fin (C + 1) => W) 0 q
  have vj : ∀ j, j ≠ 0 → v j = 0 := fun j h => Pi.single_eq_of_ne (M := fun _ : Fin (C + 1) => W) h q
  let j : Fin (C + 1) := ⟨1, by omega⟩
  have k := congrArg (fun T : Win C W →L[ℂ] Win C W => T v j) e
  have m : mat ((β : ℂ) • hops C) X v j = (β : ℂ) • X q := by
    rw [mat_at, Finset.sum_eq_single 0 (fun j' _ h => by rw [vj j' h, map_zero, smul_zero]) fun h => absurd (Finset.mem_univ _) h, v0, Matrix.smul_apply, hops, if_pos (Or.inl (show (j : ℕ) = ((0 : Fin (C + 1)) : ℕ) + 1 from rfl)), smul_eq_mul, mul_one]
  have z : mat (places C) 1 v = 0 := win_ext fun j => by
    rw [places, mat_diag, one_apply]
    by_cases h : j = 0
    · rw [h]; simp
    · rw [vj j h, smul_zero]; rfl
  simp only [comp_apply, z, map_zero] at k
  rw [places, mat_diag, m, one_apply, smul_smul] at k
  have k' := (smul_eq_zero.mp (k.trans rfl)).resolve_right hq
  have : (j : ℕ) = 1 := rfl
  rw [this] at k'
  simp [β0] at k'

end any

/-- **An atom with two levels, and any `X`.** The levels of the atom are `ω` apart, with `ω` not zero, and the light acts by the dipole of the atom. The energy between size and atom is `mat K X`, where `X` is any operator of the atom and `K` leads from no place to itself. Then no state in the window is left alone both by the energy of the window and by the dipole. -/
theorem atom_apart {C : ℕ} {ω : ℝ} (ω0 : ω ≠ 0) {K : Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ} (leave : ∀ j, K j j = 0) (X : Two →L[ℂ] Two) : Apart (whole ((ω : ℂ) • upper) (mat K X)) (mat 1 (flip 1)) := fun q one ⟨c, hc⟩ ⟨s, hs⟩ => by
  have e1 : ∀ j b, q j (!b) = s * q j b := fun j b => by
    have := congrArg (fun v : Win C Two => v j b) hs
    simpa only [mat_one, PiLp.smul_apply, flip_at, Complex.ofReal_one, one_mul, Stored.at_smul, smul_eq_mul] using this
  set w : Two := Lawstands.level false + s • Lawstands.level true with hw
  have w1 : w false = 1 := by rw [hw, Stored.at_add, Stored.at_smul, Inquanta.level_at, Inquanta.level_at]; simp
  have w2 : w true = s := by rw [hw, Stored.at_add, Stored.at_smul, Inquanta.level_at, Inquanta.level_at]; simp
  set a : Fin (C + 1) → ℂ := fun j => q j false with ha
  have qa : ∀ j, q j = a j • w := fun j => Stored.same fun b => by
    rw [Stored.at_smul]
    cases b
    · rw [w1, smul_eq_mul, mul_one]
    · rw [w2, smul_eq_mul, mul_comm]; exact e1 j false
  set k : Fin (C + 1) → ℂ := fun j => ∑ j', K j j' * a j' with hk
  have e2 : ∀ (j : Fin (C + 1)) (b : Bool), ω * (if b then a j * s else 0) + -2 * (j : ℕ) * (a j * w b) + k j * X w b = c * (a j * w b) := fun j b => by
    have := congrArg (fun v : Win C Two => v j) hc
    simp only [whole_at, mat_at, PiLp.smul_apply] at this
    have r : ∑ j', K j j' • X (q j') = k j • X w := by
      rw [hk, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j' _ => by rw [qa, map_smul, smul_smul]
    rw [r, qa] at this
    have t := congrArg (fun v : Two => v b) this
    simp only [Stored.at_add, Stored.at_smul, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, upper_at] at t
    rw [w2] at t
    push_cast at t
    rw [← t]
    cases b
    · simp
    · simp; ring
  obtain ⟨j₀, hj₀⟩ : ∃ j, a j ≠ 0 := by
    by_contra none
    push_neg at none
    have : q = 0 := win_ext fun j => by rw [qa, none, zero_smul]; rfl
    rw [this, norm_zero] at one
    exact zero_ne_one one
  have s0 : s ≠ 0 := fun z => hj₀ (by
    have := e1 j₀ true
    rw [z, zero_mul] at this
    exact this)
  have wc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ω0
  have f1 : ∀ j : Fin (C + 1), -2 * (j : ℕ) * a j + k j * X w false = c * a j := fun j => by simpa [w1] using e2 j false
  have f2 : ∀ j, ω * (a j * s) + k j * (X w true - s * X w false) = 0 := fun j => by
    have t := e2 j true
    simp only [if_true, w2] at t
    linear_combination t - s * f1 j
  set p := X w true - s * X w false with hp
  have p0 : p ≠ 0 := fun z => by
    have t := f2 j₀
    rw [z, mul_zero, add_zero] at t
    exact mul_ne_zero wc (mul_ne_zero hj₀ s0) t
  have only : ∀ j, j ≠ j₀ → a j = 0 := fun j ne => by
    by_contra h
    have g : ∀ j : Fin (C + 1), a j ≠ 0 → -2 * ((j : ℕ) : ℂ) * p - ω * s * X w false - c * p = 0 := fun j h => by
      refine (mul_eq_zero.mp ?_).resolve_left h
      linear_combination p * f1 j - X w false * f2 j
    have t : ((j : ℕ) : ℂ) * p = ((j₀ : ℕ) : ℂ) * p := by linear_combination (g j₀ hj₀ - g j h) / 2
    exact ne (Fin.ext (by exact_mod_cast mul_right_cancel₀ p0 t))
  have k0 : k j₀ = 0 := Finset.sum_eq_zero fun j _ => by
    by_cases h : j = j₀
    · rw [h, leave, zero_mul]
    · rw [only j h, mul_zero]
  have t := f2 j₀
  rw [k0, zero_mul, add_zero] at t
  exact mul_ne_zero wc (mul_ne_zero hj₀ s0) t

/-- **An atom and a size that act on each other, in closed universes with the energy zero.** The atom has two levels that are `ω` apart. The size has a window of `C + 1` levels. The energy between them is `β` times the steps of the size up and down, together with any self-adjoint operator `X` of the atom. All conditions of `Windowtime.time_with_size` hold for every `β`. -/
theorem atom_size_time {κ : Type u} [Fintype κ] [DecidableEq κ] [Nonempty κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (C : ℕ) (β : ℝ) {X : Two →L[ℂ] Two} (symX : adjoint X = X) :
    ∃ R : ℝ → Two ≃ₗᵢ[ℂ] Two, (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((ω : ℂ) • upper) w)) t) ∧ ∃ y T G l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (i : ℕ) (e : ℝ) (P : ℝ → Field Unit Two ≃ₗᵢ[ℂ] Field Unit Two) (Ψ : (κ →₀ ℕ) → Field Unit Two), |e| ≤ 1 ∧ Evolves (sizes (later e R)) P (fun _ => moved i (mat ((β : ℂ) • hops C) X)) ∧ (∀ n, ∃ v : Win C Two, Ψ n = into i v) ∧ Shown f P (beside (flip 1)) (fun k => l * ρ k) 0 Ψ (l * G) T y := by
  haveI : FiniteDimensional ℂ Two := Evenatom.two_fin
  haveI : Nontrivial Two := Evenchance.two_more
  obtain ⟨R, cont, group, hh⟩ := Atomintime.has_law (h := (ω : ℂ) • upper) (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal])
  exact ⟨R, hh, time_with_size pos diff cont group hh (Inquanta.flip_sym 1) (mat_sym (hops_star β) symX) (atom_apart ω0 (hops_leave β) X) ρ some⟩

#print axioms follows_apart
#print axioms hops_star
#print axioms hops_leave
#print axioms hops_change
#print axioms atom_apart
#print axioms atom_size_time
end Windowapart
