import JetWardLimitJets

/-! # Polynomial growth of the localized tests in every finite jet seminorm -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

namespace Pulse

def slope (p : Pulse) : Pulse where
  val := deriv p.val
  diff := (contDiff_infty_iff_deriv.mp p.diff).2
  off t ht := by
    have he : p.val =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt (x := t) |>.eventually (lt_mem_nhds ht)]
        with z hz using p.off z hz
    rw [he.deriv_eq,deriv_const']

theorem pull_d (p : Pulse) (u : R) (i : Fin 3) :
    chart.d i (p.pull u) = p.slope.pull u * chart.d i u := by
  apply eval_ext
  intro x
  rw [d_eval,map_mul,d_eval,eval_pull]
  have hp := ((contDiff_infty_iff_deriv.mp p.diff).1 (eval x u)).hasDerivAt
  have hu := ((contDiff_infty_iff_fderiv.mp (smooth u)).1 x).hasFDerivAt
  exact congrArg (fun L : Point →L[ℝ] ℝ => L (TorusSpace.axis i))
    (hp.comp_hasFDerivAt x hu).fderiv

theorem narrow_d (p : Pulse) (h f : R) (N j : ℕ) (i : Fin 3) :
    chart.d i (p.pull (zoom h N j)*f) =
      p.pull (zoom h N j)*chart.d i f +
      (N:ℝ) • (p.slope.pull (zoom h N j)*(chart.d i h*f)) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,pull_d]
  congr 1
  rw [zoom,map_add,Derivation.map_smul,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero,add_zero,
    mul_smul_comm,mul_smul_comm]
  congr 1
  ring

theorem bounded (p : Pulse) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖p.val t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn
    p.diff.continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,fun t => ?_⟩
  by_cases ht : |t| ≤ 3
  · exact (hC t (abs_le.mp ht)).trans (le_abs_self _)
  rw [p.off t (lt_of_not_ge ht),norm_zero]
  exact abs_nonneg _

theorem narrow (m : ℕ) (p : Pulse) (h f : R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N j : ℕ, 1 ≤ N →
      Jets m (C * (N:ℝ)^m) (p.pull (zoom h N j) * f) := by
  induction m generalizing p f with
  | zero =>
    obtain ⟨B,hb,hB⟩ := p.bounded
    obtain ⟨D,hd,hD⟩ := jet_bound 0 f
    refine ⟨B*D,mul_nonneg hb hd,fun N j _ k hk x => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [jet,norm_iteratedFDeriv_zero,pow_zero,mul_one]
    change ‖eval x (p.pull (zoom h N j) * f)‖ ≤ _
    rw [map_mul,eval_pull,norm_mul]
    exact mul_le_mul (hB _) (by simpa only [jet,norm_iteratedFDeriv_zero] using hD x)
      (norm_nonneg _) hb
  | succ m ih =>
    obtain ⟨B,hb,hB⟩ := ih p f
    choose D hd hD using fun i => ih p (chart.d i f)
    choose C hc hC using fun i => ih p.slope (chart.d i h*f)
    have ht : 0 ≤ ∑ i, (D i + C i) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hd i) (hc i)
    refine ⟨B + 3 * ∑ i, (D i + C i),by positivity,fun N j hn k hk x => ?_⟩
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hpow := pow_le_pow_right₀ hN (Nat.le_succ m)
    rw [add_mul]
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_assoc]
      refine jet_step m _ x (by positivity) fun i => ?_
      rw [narrow_d,jet_add,jet_smul]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_natCast]
      calc
        _ ≤ D i * (N:ℝ)^(m+1) + N * (C i * (N:ℝ)^m) := add_le_add
          ((hD i N j hn m le_rfl x).trans (mul_le_mul_of_nonneg_left hpow (hd i)))
          (mul_le_mul_of_nonneg_left (hC i N j hn m le_rfl x) (by positivity))
        _ = (D i + C i) * (N:ℝ)^(m+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (fun j _ => add_nonneg (hd j) (hc j)) (Finset.mem_univ i)) (by positivity)
    · exact le_add_of_le_of_nonneg ((hB N j hn k (Nat.le_of_lt_succ hlt) x).trans
        (mul_le_mul_of_nonneg_left hpow hb)) (by positivity)

end Pulse
#print axioms Pulse.narrow
end ADM.Quantum.JetWard.Regulated
