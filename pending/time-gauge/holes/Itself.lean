import Within
import Emission

/- **The hole by itself, and the hole together with other clocks.** The hand made from the emission of a black hole is put into the theorem about real clocks. Nothing is asked besides `Emission.Steady`. -/
namespace Itself
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Ourtime Realclocks Emission ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ν : Type*} [Fintype ν]
variable {P : ℝ → ν → V →L[ℂ] V} {x : ν → ℝ} {Φ : V} {T r v ω : ℝ} {m : ℝ → ℝ}

/-- **An evaporating black hole with a steady emission is a good clock** in the sense of `Realclocks`, with the error `|ω| √v / r`. -/
theorem good (h : Steady P x Φ T m r v) (runs : ω ≠ 0) (round : ∃ k : ℤ, ω * T = 2 * Real.pi * k) : Good (fun _ : Unit => fun t => dial (P t) x m T ω) Φ T ω (|ω| * √v / r) where
  one := h.one
  small t t0 tT _ := h.dial_small ω t t0 tT
  shows _ t0 tT _ := h.shows ω t0 tT
  runs := runs
  round := round

/-- **The hole is one fixed thing inside the universe.** Let there be a law `U`, and let the reading `P` of what is outside be the same at all times. Then the hand of the hole is one fixed operator, and it is a clock in the sense of `Within`. So everything in `Within.time` holds for the hole alone, and no label is added to the universe. -/
theorem fixed {U : ℝ → V ≃ₗᵢ[ℂ] V} {P : ν → V →L[ℂ] V} (reads : Reading P) (h : Steady (Emission.back U P) x Φ T m r v) (runs : ω ≠ 0) (round : ∃ k : ℤ, ω * T = 2 * Real.pi * k) : Within.Clock (fun _ => dial P x m T ω) (fun t => U t Φ) T ω (|ω| * √v / r) where
  one _ _ _ := (LinearIsometryEquiv.norm_map _ _).trans h.one
  small _ _ _ := reads.small fun _ => (turn_norm _).le
  shows t t0 tT := by
    have e : dial (Emission.back U P t) x m T ω Φ - turn (ω * t) • Φ = (U t).symm (dial P x m T ω (U t Φ) - turn (ω * t) • U t Φ) := by
      rw [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply, dial, dial, hand_apply, hand_apply, map_sum]
      simp only [back_apply, map_smul]
    have := h.shows ω t0 tT
    rwa [e, LinearIsometryEquiv.norm_map] at this
  runs := runs
  round := round

variable [Fact (0 < T)] {K : ℕ}

/-- **An evaporating black hole alone makes a time.** Let the emission be as in `Steady`, and let the hand turn a whole number of times in the stretch. Let `δ = |ω| √v / r` be its error, and let `K` be any number of moments with `(K - 1) δ < 1`. Then there is a universe without outside time, with the state `same Φ`, in which the hand of the hole is one single thing. The moments `(good h runs round).moment K θ` are made from this hand and from nothing else, and:

* Nothing changes: the movement does nothing to the state.
* The state is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement takes each moment exactly to the next.
* In every moment the hole shows this moment, up to `(4 (K - 1) + 1) δ + 2 / √K`.
* In every moment everything else shows what it shows at the outside time of this moment. Let `B t` be anything that can be asked at the time `t`, of size at most `c`, and let its average change by at most `η` as long as the hand should turn by at most `q`. Then in the moment of the time `s` its average is the one at the time `s`, up to `η + 4 c (K - 1) δ + 16 c / (K q)`. -/
theorem alone (h : Steady P x Φ T m r v) (runs : ω ≠ 0) (round : ∃ k : ℤ, ω * T = 2 * Real.pi * k) (hK : K ≠ 0) {δ : ℝ} (hδ : δ = |ω| * √v / r) (fits : (K - 1) * δ < 1) :
    (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
    Orthonormal ℂ (fun k : Fin K => (good h runs round).moment K (2 * Real.pi * (k : ℕ) / K)) ∧
    same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, (good h runs round).moment K (2 * Real.pi * (k : ℕ) / K) ∧
    (∀ t θ, slide t ((good h runs round).moment K θ) = (good h runs round).moment K (θ + ω * t)) ∧
    (∀ θ, ‖whole (fun t => dial (P t) x m T ω) ((good h runs round).moment K θ) - turn θ • (good h runs round).moment K θ‖ ≤ (4 * (K - 1) + 1) * δ + 2 / √K) ∧
    ∀ (B : ℝ → V →L[ℂ] V) (c s q η : ℝ), 0 ≤ s → s < T → 0 < q → 0 ≤ η → (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) →
      (∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ q → ‖⟪Φ, B t Φ⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η) →
      ‖⟪(good h runs round).moment K (ω * s), whole B ((good h runs round).moment K (ω * s))⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η + 4 * c * ((K - 1) * δ) + 16 * c / (K * q) := by
  subst hδ
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := time (good h runs round) hK fits
  exact ⟨a1, a2, a3, a4, a5 (), a6⟩

/-- **Good clocks show the moments that other good clocks make.** `a` and `b` are two groups of clocks with the errors `δ` and `δ'`. The moments are made by the clocks `a` alone. Then in each of these moments every clock of `b` shows this moment, up to `δ' + 4 (K - 1) δ + 2 / √K`. Nothing is asked about whether the two groups disturb each other. -/
theorem other {ι κ : Type*} [Fintype ι] [Nonempty ι] [Nonempty κ] {a : ι → ℝ → V →L[ℂ] V} {b : κ → ℝ → V →L[ℂ] V} {δ δ' : ℝ} (h : Good a Φ T ω δ) (h' : Good b Φ T ω δ') (hK : K ≠ 0) (j : κ) (θ : ℝ) : ‖whole (b j) (h.moment K θ) - turn θ • h.moment K θ‖ ≤ δ' + 4 * (K - 1) * δ + 2 / √K := by
  have d := h.close hK θ
  have q := h'.ideal_shows hK (turn_norm θ) j
  set y := h.moment K θ
  set z := ideal (T := T) ω Φ K (turn θ)
  have n : ‖whole (T := T) (b j) (y - z)‖ ≤ ‖y - z‖ := by simpa using (whole (T := T) (b j)).le_of_opNorm_le (whole_small fun t t0 tT => h'.small t t0 tT j) (y - z)
  have e : whole (b j) y - turn θ • y = whole (b j) (y - z) + (whole (b j) z - turn θ • z) - turn θ • (y - z) := by
    rw [map_sub, smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, turn_norm, one_mul]
  linarith [norm_add_le (whole (b j) (y - z)) (whole (b j) z - turn θ • z)]

/-- **An evaporating black hole joins any crowd of clocks.** The clocks `a` make the moments without the hole, and their error `δ` sets how many moments there are. In each of these moments the hole shows this moment, up to `|ω| √v / r + 4 (K - 1) δ + 2 / √K`. So if the clocks are much better than the hole and `K` is large, what remains is the error of the hole itself. -/
theorem joins {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ → V →L[ℂ] V} {δ : ℝ} (k : Good a Φ T ω δ) (h : Steady P x Φ T m r v) (hK : K ≠ 0) (θ : ℝ) :
    ‖whole (fun t => dial (P t) x m T ω) (k.moment K θ) - turn θ • k.moment K θ‖ ≤ |ω| * √v / r + 4 * (K - 1) * δ + 2 / √K :=
  other k (good h k.runs k.round) hK () θ

#print axioms good
#print axioms fixed
#print axioms alone
#print axioms other
#print axioms joins
end Itself
