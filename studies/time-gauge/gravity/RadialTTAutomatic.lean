import RadialTTPairing

/-! # Every complex canonical solution has exactly one entire continuation -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

variable {x p : ℝ → ℂ}

theorem History.expand (hc : c ≠ 0) (hk : 0 < k) (h : History c k x p) :
    ∃ A B : ℂ, ∀ t, x t = A*X c k t + B*X c (-k) t ∧
      p t = A*P c k t + B*P c (-k) t := by
  let W := -Complex.I * (k:ℂ)^3 / (hubble c:ℂ)^2
  have hw : W ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hk.ne'))) (pow_ne_zero 2 (rate_ne hc))
  refine ⟨wedge x p (X c (-k)) (P c (-k)) 0 / W,
    wedge (X c k) (P c k) x p 0 / W,fun t => ?_⟩
  rw [← h.conserved (backwards hc k) t,← (history hc k).conserved h t]
  have w : wedge (X c k) (P c k) (X c (-k)) (P c (-k)) t = W := fundamental hc k t
  unfold wedge at *
  constructor
  · field_simp
    linear_combination -x t * w
  · field_simp
    linear_combination -p t * w

structure Represents (c : ℝ) (x p : ℝ → ℂ) (F : ℂ → ℂ) : Prop where
  entire : AnalyticOnNhd ℂ F univ
  x_eq : ∀ t, x t = position c F t
  p_eq : ∀ t, p t = momentum c F t

theorem Represents.eq {G : ℂ → ℂ} (hc : c ≠ 0) (a : Represents c x p F)
    (b : Represents c x p G) : F = G := by
  have t : Tendsto (path c) (𝓝[≠] 0) (𝓝[≠] (path c 0)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(path_rate hc 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using
      (path_injective hc).ne (show r ≠ 0 from hr)
  exact a.entire.eq_of_frequently_eq b.entire (t.frequently
    (Eventually.of_forall fun s => (a.x_eq s).symm.trans (b.x_eq s)).frequently)

theorem History.continuation (hc : c ≠ 0) (hk : 0 < k) (h : History c k x p) :
    ∃! F, Represents c x p F := by
  obtain ⟨A,B,e⟩ := h.expand hc hk
  let G (z : ℂ) := A * profile k z + B * profile (-k) z
  have g : Represents c x p G := by
    refine ⟨fun z hz => (analyticAt_const.mul (analytic k z hz)).add
      (analyticAt_const.mul (analytic (-k) z hz)),fun t => (e t).1,fun t => ?_⟩
    have d (t : ℂ) : deriv G t = A * deriv (profile k) t + B * deriv (profile (-k)) t :=
      ((((analytic k t (mem_univ _)).differentiableAt.hasDerivAt.const_mul A).add
        ((analytic (-k) t (mem_univ _)).differentiableAt.hasDerivAt.const_mul B))).deriv
    rw [(e t).2,P,P,momentum,momentum,momentum,d]
    ring
  exact ⟨G,g,fun _ u => u.eq hc g⟩

theorem Represents.canonical (h : History c k x p) (g : Represents c x p F) :
    Canonical c k F := by
  rw [funext g.x_eq,funext g.p_eq] at h
  exact fun t => ⟨h.dx t,h.dp t⟩

#print axioms History.expand
#print axioms History.continuation
#print axioms Represents.canonical

end ADM.Quantum.HJ.RadialTT
