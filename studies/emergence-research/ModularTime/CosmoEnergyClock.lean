import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.Cosmo
open Real

/-!
# Algebraic formalization of the finite-harmonic energy-integral clock (`CLOCK-GEOMETRY.md`)

Formalizes the three core algebraic pillars of `CLOCK-GEOMETRY.md` so that it
can be compared directly with the strictly lower-order linear two-point
correlator theorem (`CosmoClock`, `CosmoRecovery`):
1. `su11_rank_nonzero`: the uncertainty floor `h > 0`, `b² + d² < h²` together
   with the `su(1,1)` commutator expectations forces full uncentered rank 3.
2. `energy_two_harmonic`: Eqs. (3) and (5) recover `t`, `dt/du`, and `t''/t'`
   from two finite harmonics.
3. `energy_one_harmonic`: Eq. (6) recovers `r³` and `K = k² v²` from one
   harmonic on a `C⁶` dial.
-/

/-- Uncentered rank-3 theorem (`CLOCK-GEOMETRY.md` §4): if `h > 0` and
`b² + d² < h²`, then the zero-mean condition `α h + β b + η d = 0` and the
`su(1,1)` commutator conditions `η h + α d = 0`, `β h + α b = 0` force
`α = β = η = 0`. -/
theorem su11_rank_nonzero {h b d α β η : ℝ}
    (hh : 0 < h) (hunc : b^2 + d^2 < h^2)
    (hmean : α * h + β * b + η * d = 0)
    (hc1 : η * h + α * d = 0) (hc2 : β * h + α * b = 0) :
    α = 0 ∧ β = 0 ∧ η = 0 := by
  have h1 : α * (h^2 - b^2 - d^2) = 0 := by
    have e : α * (h^2 - b^2 - d^2) =
        h * (α * h + β * b + η * d) - b * (β * h + α * b) - d * (η * h + α * d) := by ring
    rw [e, hmean, hc2, hc1]; ring
  have hpos : h^2 - b^2 - d^2 ≠ 0 := by linarith
  have hα : α = 0 := (mul_eq_zero.mp h1).resolve_right hpos
  rw [hα, zero_mul, add_zero] at hc1 hc2
  exact ⟨hα, (mul_eq_zero.mp hc2).resolve_right hh.ne',
    (mul_eq_zero.mp hc1).resolve_right hh.ne'⟩

/-- Two-harmonic inversion (`CLOCK-GEOMETRY.md` Eqs. (3), (5)). -/
theorem energy_two_harmonic {k l t v n dn ddn : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k ≠ l) (ht : 0 < t) (hv : v ≠ 0) :
    let r := v / t
    let Kk := k^2 * v^2
    let Kl := l^2 * v^2
    let a := 6 * n - 2 * r
    let bk := 4 * dn - 11 * n^2 + 6 * r * n + r^2 - 4 * Kk
    let bl := 4 * dn - 11 * n^2 + 6 * r * n + r^2 - 4 * Kl
    let ck := ddn - 7 * n * dn + 6 * n^3 + 2 * r * dn - 4 * r * n^2 - n * r^2 - r^3 + 4 * Kk * n
    let cl := ddn - 7 * n * dn + 6 * n^3 + 2 * r * dn - 4 * r * n^2 - n * r^2 - r^3 + 4 * Kl * n
    let L := -(bk - bl) / (4 * (k^2 - l^2))
    let n_rec := -(ck - cl) / (bk - bl)
    let r_rec := 3 * n_rec - a / 2
    L = v^2 ∧ n_rec = n ∧ r_rec = r ∧ √L / |r_rec| = t ∧ (√L / |r_rec|) * r_rec = v := by
  intro r Kk Kl a bk bl ck cl L n_rec r_rec
  have hsq : k^2 - l^2 ≠ 0 := by
    intro h
    have : (k - l) * (k + l) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hkl (sub_eq_zero.mp h1)
    · linarith
  have hb : bk - bl = -(4 * v^2 * (k^2 - l^2)) := by dsimp only [bk, bl, Kk, Kl]; ring
  have hc : ck - cl = 4 * v^2 * (k^2 - l^2) * n := by dsimp only [ck, cl, Kk, Kl]; ring
  have hL : L = v^2 := by dsimp only [L]; rw [hb]; field_simp
  have hn : n_rec = n := by
    dsimp only [n_rec]; rw [hc, hb]; field_simp
  have hr : r_rec = r := by dsimp only [r_rec, a]; rw [hn]; ring
  have ht_rec : √L / |r_rec| = t := by
    rw [hL, hr, Real.sqrt_sq_eq_abs]
    dsimp only [r]
    rw [abs_div, abs_of_pos ht]
    have hvabs : |v| ≠ 0 := abs_ne_zero.mpr hv
    field_simp
  refine ⟨hL, hn, hr, ht_rec, ?_⟩
  rw [ht_rec, hr]; dsimp only [r]; field_simp

/-- Single-harmonic `C⁶` identities (`CLOCK-GEOMETRY.md` Eq. (6)). -/
theorem energy_one_harmonic {r n dn ddn K : ℝ} :
    let a := 6 * n - 2 * r
    let dr := r * (n - r)
    let dK := 2 * n * K
    let da := 6 * dn - 2 * dr
    let dda := 6 * ddn - 2 * (dr * (n - r) + r * (dn - dr))
    let b := 4 * dn - 11 * n^2 + 6 * r * n + r^2 - 4 * K
    let db := 4 * ddn - 22 * n * dn + 6 * (dr * n + r * dn) + 2 * r * dr - 4 * dK
    let c := ddn - 7 * n * dn + 6 * n^3 + 2 * r * dn - 4 * r * n^2 - n * r^2 - r^3 + 4 * K * n
    9 / 32 * (dda - a * da + a^3 / 18 - db - 2 * c) = r^3 ∧
    2 * r^2 / 9 - b / 4 - 11 * a^2 / 144 + da / 6 = K := by
  intro a dr dK da dda b db c
  dsimp only [a, dr, dK, da, dda, b, db, c]
  constructor <;> ring

end ModularTime.Cosmo
