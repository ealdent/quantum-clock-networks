import Ownlaw
import Atomintime
import Sizepaths

/- **The atom of this study.** Its energy is `ω` in the upper level and zero in the lower one, and its dipole (`flip 1`) acts on the light. Dipole, sign and their product are three basic quantities in the sense of `Threeways` (`ways`). `atom_law` is `Ownlaw.law_in_universe` for this atom: the state that never changes says how far the two levels are apart, how strongly the atom acts on each wave and how fast each wave turns, all in one common unit. -/
namespace Atomlaw
open ContinuousLinearMap hiding flip
open Waveclocks (Field)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Sizepaths (sign sign_at sign_sym)
open Anymatter (floor)
open Strongstate (later)
open Populated (sizes)
open Waveclocks (beside)
open Timeandchange Threeways Lawsteps Ownlaw

theorem two_same {A B : Two →L[ℂ] Two} (h : ∀ v b, A v b = B v b) : A = B := ContinuousLinearMap.ext fun v => Stored.same (h v)

theorem flip_flip : flip 1 * flip 1 = 1 := two_same fun v b => by
  rw [mul_apply, Inquanta.flip_at, Inquanta.flip_at, one_apply, Bool.not_not]
  simp

theorem sign_sign : sign * sign = 1 := two_same fun v b => by
  rw [mul_apply, one_apply, sign_at, sign_at, sign_at]
  cases b <;> simp

theorem flip_sign : flip 1 * sign = -(sign * flip 1) := two_same fun v b => by
  rw [ContinuousLinearMap.neg_apply, mul_apply, mul_apply, Inquanta.flip_at, ← neg_one_smul ℂ (sign (flip 1 v)), Stored.at_smul, sign_at, sign_at, Inquanta.flip_at, Inquanta.flip_at]
  cases b <;> simp

/-- Two quantities whose squares are one and which anticommute give three basic quantities. -/
noncomputable def pair {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (x z : W →L[ℂ] W) (sx : adjoint x = x) (sz : adjoint z = z) (xx : x * x = 1) (zz : z * z = 1) (xz : x * z = -(z * x)) : Ways W where
  s := ![x, -Complex.I • (z * x), z]
  star i := match i with
    | 0 => sx
    | 1 => by
      show adjoint (-Complex.I • (z * x)) = -Complex.I • (z * x)
      have e : adjoint (z * x) = x * z := by rw [ContinuousLinearMap.mul_def, adjoint_comp, sz, sx]; rfl
      rw [LinearIsometryEquiv.map_smulₛₗ, e, xz]
      simp
    | 2 => sz
  one i := match i with
    | 0 => xx
    | 1 => by
      have e : z * x * (z * x) = -1 := by
        calc z * x * (z * x) = z * (x * z) * x := by simp only [mul_assoc]
          _ = -(z * z * (x * x)) := by rw [xz, mul_neg z, neg_mul]; simp only [mul_assoc]
          _ = -1 := by rw [zz, xx, one_mul]
      show (-Complex.I • (z * x)) * (-Complex.I • (z * x)) = 1
      rw [smul_mul_smul_comm, e]
      simp
    | 2 => zz
  next0 := by
    show x * (-Complex.I • (z * x)) = Complex.I • z
    rw [mul_smul_comm, ← mul_assoc, xz, neg_mul, mul_assoc, xx, mul_one, smul_neg, neg_smul, neg_neg]
  next1 := by
    show (-Complex.I • (z * x)) * z = Complex.I • x
    rw [smul_mul_assoc, mul_assoc, xz, mul_neg, ← mul_assoc, zz, one_mul, smul_neg, neg_smul, neg_neg]
  next2 := by
    show z * x = Complex.I • -Complex.I • (z * x)
    rw [smul_smul]
    simp

theorem pair_mix {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {x z : W →L[ℂ] W} (sx : adjoint x = x) (sz : adjoint z = z) (xx : x * x = 1) (zz : z * z = 1) (xz : x * z = -(z * x)) (r s : ℝ) : (pair x z sx sz xx zz xz).mix ![r, 0, s] = (r : ℂ) • x + (s : ℂ) • z := by
  show (r : ℂ) • x + ((0 : ℝ) : ℂ) • _ + (s : ℂ) • z = _
  simp

universe v

section general
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The atom in the closed universe follows another law**: its levels are `ω'` apart, the waves have the rates `f'`, and the atom acts on the wave `k` with the strength `l * r' k`. In the light of `Ψ` it obeys Schrödinger's equation with these numbers up to a rest of `Δ`. `u` is one in the upper level and zero in the lower one, and `x` is the dipole. -/
def Fits (x u : W →L[ℂ] W) {κ : Type*} [Fintype κ] (l : ℝ) (f' r' : κ → ℝ) (ω' : ℝ) (Ψ : (κ →₀ ℕ) → Field Unit W) (Δ : ℝ) : Prop := ∃ (R' : ℝ → W ≃ₗᵢ[ℂ] W) (e' : ℝ) (rest : (κ → ℂ) → Field Unit W) (E' : ℝ), (∀ w t, HasDerivAt (fun t => (R' t).symm w) (Complex.I • (R' t).symm (((ω' : ℂ) • u) w)) t) ∧ Courses.Course (Portrait.area κ) (Lightclock.turned f') (sizes (later e' R')) (Asklight.push fun k => ((l * r' k : ℝ) : ℂ) • beside (κ := Unit) x) (Asklight.seen Ψ) rest E' Δ

/-- `atom_law` for everything with two levels: `x` is the dipole, and `u` is one in the upper level and zero in the lower one. -/
theorem levels_law [FiniteDimensional ℂ W] [Nontrivial W] {x u : W →L[ℂ] W} (sx : adjoint x = x) (sz : adjoint (1 - (2 : ℂ) • u) = 1 - (2 : ℂ) • u) (xx : x * x = 1) (zz : (1 - (2 : ℂ) • u) * (1 - (2 : ℂ) • u) = 1) (xz : x * (1 - (2 : ℂ) • u) = -((1 - (2 : ℂ) • u) * x)) {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0)
    {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((ω : ℂ) • u) w)) t) :
      ∃ C y T G l₀ : ℝ, 0 ≤ C ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside x) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
        Fits x u l f ρ ω Ψ (l * G) ∧ ∀ (f' r' : κ → ℝ) (ω' Δ : ℝ), 0 ≤ Δ → Fits x u l f' r' ω' Ψ Δ → ∃ t : ℝ, |ω' - t * ω| ≤ C * (Δ + l * |t|) ∧ ∀ k, |r' k - t * ρ k| ≤ C * (Δ + l * |t|) ∧ |ρ k| * |f' k - t * f k| ≤ C * (Δ + l * |t|) := by
  set S := pair x (1 - (2 : ℂ) • u) sx sz xx zz xz
  have own : ∀ ω : ℝ, (ω : ℂ) • u = ((ω / 2 : ℝ) : ℂ) • 1 + S.mix ![0, 0, -ω / 2] := fun ω => by
    rw [pair_mix]
    push_cast
    module
  have dip : ∀ r : ℝ, (r : ℂ) • x = S.mix ![r, 0, 0] := fun r => by rw [pair_mix, Complex.ofReal_zero, zero_smul, add_zero]
  have one : x = S.mix ![1, 0, 0] := by simpa using dip 1
  have hh' := hh
  rw [own] at hh'
  have apart : cross ![0, 0, -ω / 2] ![1, 0, 0] ≠ 0 := fun h => ω0 (by
    have := congrFun h 1
    rw [cross_1] at this
    simpa using this)
  obtain ⟨C, y, T, G, l₀, C0, y0, T0, G0, l₀0, all⟩ := law_in_universe S pos diff cont group hh' apart ρ some
  refine ⟨2 * C, y, T, G, l₀, by positivity, y0, T0, G0, l₀0, fun l l0 le => ?_⟩
  obtain ⟨e, i, Ψ, e1, size, shown, ⟨r', E', c⟩, law⟩ := all l l0 le
  have couple : ∀ (r : κ → ℝ), (fun k => beside (κ := Unit) ((l : ℂ) • S.mix ![r k, 0, 0])) = fun k => ((l * r k : ℝ) : ℂ) • beside (κ := Unit) x := fun r => funext fun k => by
    rw [← dip, smul_smul, ← Complex.ofReal_mul, Atomlight.beside_smul]
  rw [← one] at shown c
  refine ⟨e, i, Ψ, e1, size, shown, ⟨R, e, r', E', hh, c⟩, fun f' r' ω' Δ Δ0 ⟨R', e', r, E', gen, c⟩ => ?_⟩
  obtain ⟨t, h⟩ := law ⟨f', ![0, 0, -ω' / 2], fun k => ![r' k, 0, 0]⟩ Δ Δ0 ⟨ω' / 2, e', R', r, E', by rw [← own]; exact gen, by rw [couple r']; exact c⟩
  have b0 : 0 ≤ C * (Δ + l * |t|) := by positivity
  have h2 := h.own 2
  have h3 := fun k => h.acts k 0
  simp at h2 h3
  refine ⟨t, ?_, fun k => ⟨(h3 k).trans (by linarith), (h.rate k).trans (by linarith)⟩⟩
  have e : ω' - t * ω = -2 * (-ω' / 2 - t * (-ω / 2)) := by ring
  rw [e, abs_mul, abs_neg, abs_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 zero_le_two

end general

/-- **The universe with an atom says how far its levels are apart, how strongly it acts on each wave and how fast each wave turns**, all in one common unit. The true numbers are `ω`, `ρ` and `f`. For every small strength `l` of single quanta there is a closed universe with the energy zero and with one state that never changes, in which the light shows a time and the atom changes in it. If the atom follows the law with any other numbers `ω'`, `r'` and `f'` up to a rest of `Δ`, then these numbers are `t` times the true ones up to `C * (Δ + l * |t|)`, with one `t` for all. -/
theorem atom_law {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) :
    ∃ R : ℝ → Two ≃ₗᵢ[ℂ] Two, (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((ω : ℂ) • upper) w)) t) ∧
      ∃ C y T G l₀ : ℝ, 0 ≤ C ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit Two), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside (flip 1)) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
        Fits (flip 1) upper l f ρ ω Ψ (l * G) ∧ ∀ (f' r' : κ → ℝ) (ω' Δ : ℝ), 0 ≤ Δ → Fits (flip 1) upper l f' r' ω' Ψ Δ → ∃ t : ℝ, |ω' - t * ω| ≤ C * (Δ + l * |t|) ∧ ∀ k, |r' k - t * ρ k| ≤ C * (Δ + l * |t|) ∧ |ρ k| * |f' k - t * f k| ≤ C * (Δ + l * |t|) := by
  haveI : FiniteDimensional ℂ Two := Evenatom.two_fin
  haveI : Nontrivial Two := Evenchance.two_more
  obtain ⟨R, cont, group, hh⟩ := Atomintime.has_law (h := (ω : ℂ) • upper) (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal])
  exact ⟨R, hh, levels_law (Inquanta.flip_sym 1) sign_sym flip_flip sign_sign flip_sign pos diff ρ some ω0 cont group hh⟩

#print axioms two_same
#print axioms flip_flip
#print axioms sign_sign
#print axioms flip_sign
#print axioms pair_mix
#print axioms levels_law
#print axioms atom_law
end Atomlaw
