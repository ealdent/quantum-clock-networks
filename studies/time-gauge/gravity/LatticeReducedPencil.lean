import LatticeReducedInverse

/-! # Exact vacuum pencil with an all-mode orthogonal correction -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)

theorem nonlinear (S : Finset Site) (x : Data) (F : Mat → RHS) (M : ℝ)
    (hm : 0 < M) (base : Source (F 0) (M/400))
    (lip : ∀ {X Y : Mat} {a : ℝ}, Safe (metricField S x) X (2*M) → 0 ≤ a → a ≤ 2*M →
      Safe (metricField S x) Y a → Source (F (X+Y) - F X - linear Y) (a/800)) :
    ∃ Z, Regular Z (2*M) ∧ F Z = 0 := by
  refine solve Regular Source linear F 400 M 3 (by norm_num) hm
    (by norm_num) Regular.zero (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    (Regular.complete hm) (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    Source.sep (fun ha => (ha.safe S x).linear) (fun _ hb => inverse hb.neg) base ?_
  intro X Y a hx h₀ h₁ hy
  norm_num
  exact lip (hx.safe S x) h₀ h₁ (hy.safe S x)

theorem periodic_solution {S : Finset Site} {x y : Data} {c : ℝ} {F : ℝ → R} (hc : c ≠ 0) (hz : charge S x y = 0)
    (hf : Taylor (metricField S x) F) :
    ∃ M, 0 < M ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ∃ Z, Regular Z (2*M) ∧
      system (metricField S x) (metricField S y) c F δ Z = 0 := by
  have hh := metric_tt S x
  have hk := metric_tt S y
  obtain ⟨H,hH⟩ := control hh.trig
  obtain ⟨K,hK,kcost⟩ := Mcost.fixed hk.trig
  obtain ⟨B,hB,hF⟩ := taylor_cost hf hh
  obtain ⟨W,_,hW⟩ := taylor_cost Taylor.inverse hh
  let M := 400*(|2/c| * B + 27*H*K + 1)
  have hm : 0 < M := by
    have := hH.cost.nonneg
    unfold M
    positivity
  have he (j : I) : avg (flux (metricField S x) (metricField S y) j) = 0 := by
    rw [charge_mean,hz]
    rfl
  refine ⟨M,hm,?_⟩
  filter_upwards [hF,hW,amp_near (path_q hh.sym),
    param_limit.eventually (small_rates H K M W c)] with δ h₁ h₂ h₃ h₄
  apply nonlinear S x _ M hm
  · rw [show M / 400 = |2/c| * B + 27*H*K + 1 by unfold M; ring]
    exact source_initial c hH kcost he h₁
  · exact fun hx h₀ ha hy => source_step F hc hH kcost h₂ (param_cost δ) h₃ h₄ hx h₀ ha hy

theorem converged {S : Finset Site} {x p : Data} {c : ℝ} (hc : c ≠ 0) (hz : charge S x p = 0) :
    ∃ (δ r : ℝ) (Z : Mat), 0 < δ ∧ Regular Z r ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        residual (metricField S x) c t (lifted δ (metricField S p) Z t) = 0 ∧
        flux (g (path (metricField S x) t)).q (lifted δ (metricField S p) Z t) = 0 := by
  have hh := metric_tt S x
  have hk := metric_tt S p
  obtain ⟨F,hf,he⟩ := residual_start hh hk c
  obtain ⟨M,_,hw⟩ := periodic_solution hc hz hf
  obtain ⟨δ,hd,Z,hs,heq⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hw.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,2*M,Z,hd,hs,from_periodic hh hk hc hd (fun s => (hs.normal s).sym) heq he⟩

variable {S : Finset Site} {x p : Data} {c : ℝ}

/-- Stronger than the statement for the charge-compatible complement.
The correction has no component in any nonzero TT wave. -/
theorem exact_pencil (hc : c ≠ 0) (hz : charge S x p = 0) :
    ∃ (δ r : ℝ) (Z : Mat) (W : ℝ → State R), 0 < δ ∧ Regular Z r ∧
      (∀ t, (W t).P = c • (volumeCovector (path (metricField S x) t) 1).1 +
        lifted δ (metricField S p) Z t) ∧
      LatticeCharge.Extension 0 c S x p (path (metricField S x))
        (fun t => pack ((W t).P,(W t).ρ)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (g (path (metricField S x) t)).q = delta + t • metricField S x ∧
        Vacuum c (path (metricField S x) t) (W t) := by
  obtain ⟨δ,r,Z,hd,hz,he⟩ := converged hc hz
  have hs := lifted_symm (δ := δ) (metric_tt S p).sym (fun s => (hz.normal s).sym)
  let W := fun t => initial (path (metricField S x) t) c (lifted δ (metricField S p) Z t) (hs t)
  refine ⟨δ,r,Z,W,hd,hz,fun _ => rfl,?_,?_⟩
  · simp only [W,fixture]
    exact lift_smooth S x p c hd hz.cost
  · filter_upwards [he,path_q (metric_tt S x).sym] with t ht hq
    exact ⟨hq,vacuum_of_shifted (metric_tt S x).sym (hs t) ht.1 ht.2⟩

#print axioms exact_pencil
#print axioms converged
end ADM.Quantum.LatticeReduced
