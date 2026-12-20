import Formal.ClockSpectralDirectionChannels

/-!
Every pair of equal-rate products gives an invariant of
common translation. Time reversal conjugates it. A nonreal
value forces uniform separation of the coefficient sets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}

theorem moving (ω : I → ℝ) (c : I → ℂ) (t : ℝ) (m : I → ℕ) :
    word (amplitudes ω c t true) m = word c m * rotation (rate ω m) t := by
  rw [← rotating]
  simp only [word,amplitudes,if_true,mul_pow,prod_mul_distrib]

theorem invariant (c : I → ℂ) (t : ℝ) {m n : I → ℕ} (e : rate ω m = rate ω n) :
    moment (amplitudes ω c t true) m n = moment c m n := by
  rw [moment,moving,moving,e,map_mul,moment]
  have b : rotation (rate ω n) t * conj (rotation (rate ω n) t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mod_one,one_pow,Complex.ofReal_one]
  conv => rhs; rw [← mul_one (word _ _ * _),← b]
  ring

theorem reverse_invariant (c : I → ℂ) (t : ℝ) {m n : I → ℕ} (e : rate ω m = rate ω n) :
    moment (amplitudes ω c t false) m n = conj (moment c m n) := by
  rw [← invariant c t e]
  simp [moment,word,amplitudes]

theorem apart (w : Witness ω c) :
    ∃ δ > (0 : ℝ), ∀ t u, ∃ i, δ ≤ ‖amplitudes ω c t true i - amplitudes ω c u false i‖ := by
  obtain ⟨m,n,e,p⟩ := w
  let K := Set.univ.pi (fun i => Metric.closedBall (0:ℂ) ‖c i‖)
  have k : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have b (t : ℝ) (f : Bool) : amplitudes ω c t f ∈ K := fun i _ => by
    rw [Metric.mem_closedBall,dist_zero_right,norm_amplitudes]
  have l : Continuous (fun x => moment x m n) := by
    unfold moment word
    fun_prop
  have a : 0 < dist (moment c m n) (conj (moment c m n)) :=
    dist_pos.mpr (Ne.symm (mt real_iff.mpr p))
  obtain ⟨δ,d,g⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous l.continuousOn) _ a
  refine ⟨δ,d,fun t u => ?_⟩
  by_contra! r
  have h := g _ (b t true) _ (b u false)
    ((dist_pi_lt_iff d).mpr (fun i => by rw [dist_eq_norm]; exact r i))
  rw [invariant _ _ e,reverse_invariant _ _ e] at h
  exact (lt_irrefl _ h)

end ClockNetwork.SpectralDirection
