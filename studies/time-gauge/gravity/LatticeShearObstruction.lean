import LatticeShearLimit

/-! # A missing Einstein momentum equation

This weak projected equation uses the shifted momentum evaluated on
a chart path. Its right hand side is the actual negative derivative of
the ADM generator, holding shifted momentum and the two smearings fixed.
-/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


def shearReading (u : LatticeChart.Chart S 0 c) (θ : Tensor R) (d : Input S) :=
  avg (pair θ ((u.W d).P - c • (volumeCovector (u.z d) 1).1))

theorem reading_zero {θ : Tensor R} (h : Probe θ) (d : Input S) :
    shearReading u θ d = 0 := by
  have e : (u.W d).P = c • (volumeCovector (u.z d) 1).1 + u.P d := rfl
  rw [shearReading,e,add_sub_cancel_left,chart_momentum u h d]

theorem shear_equation_fails {k : Lattice} (hk : k ≠ 0) {p : Coord S}
    {t : ℝ} {N : R} {X : Vec R} (hf : response u k p t N X ≠ 0)
    (d : ℝ → Input S) (r : ℝ) (hd : d r = (0,0,t • p)) :
    ¬HasDerivAt (fun s => shearReading u (shear k) (d s))
      (force c N X (shear k) (u.P (d r)) (u.sym _)) r := by
  intro h
  simp only [reading_zero u (shear_probe hk)] at h
  have he := h.unique (hasDerivAt_const r (0:ℝ))
  rw [hd] at he
  exact hf he

theorem no_path (i : ↥S) (b : Fin 2) (N : ℝ → R) (X : ℝ → Vec R) {a : ℝ}
    (ha : a ≠ 0) (hN : Tendsto (fun t => avg ((N t - a • (1:R))^2)) (𝓝[≠] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      LatticeExact.Vacuum c (flat 0) (u.W (0,0,t • unitCoord i b)) ∧
      ∀ (d : ℝ → Input S) (r : ℝ), d r = (0,0,t • unitCoord i b) →
        ¬HasDerivAt (fun s => shearReading u (shear i.val.1.val) (d s))
           (force c (N t) (X t) (shear i.val.1.val) (u.P (d r)) (u.sym _)) r := by
  filter_upwards [force_eventually u i b N X ha hN,
    mem_nhdsWithin_of_mem_nhds (small_ray u (unitCoord i b))] with t hf ht
  exact ⟨flat_vacuum u ht,shear_equation_fails u (TensorForm.forward_ne i.val.1.property) hf⟩

theorem positive_weight {N F : R} (hn : N ≠ 0)
    (h : ∀ y, 0 ≤ eval y N) (hf : ∀ y, 1/2 < eval y F) :
    (1/2:ℝ) * avg N < avg (N * F) ∧ 0 < avg N := by
  obtain ⟨x,hx⟩ : ∃ x, eval x N ≠ 0 := by
    by_contra! he
    exact hn (eval_ext fun y => by rw [he,map_zero])
  have hp := lt_of_le_of_ne (h x) hx.symm
  have ed (y : Point) :
      eval y (N * F - (1/2:ℝ) • N) = eval y N * (eval y F-1/2) := by
    rw [map_sub,map_mul,map_smul,smul_eq_mul]
    ring
  have e := avg_pos_of_point (N * F - (1/2:ℝ) • N)
    (fun y => by rw [ed]; exact mul_nonneg (h y) (sub_nonneg.mpr (hf y).le)) x
    (by rw [ed]; exact mul_pos hp (sub_pos.mpr (hf x)))
  rw [map_sub,map_smul,smul_eq_mul,sub_pos] at e
  exact ⟨e,avg_pos_of_point N h x hp⟩

theorem positive_lapse (i : ↥S) (b : Fin 2) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ (N : R) (_ : N ≠ 0) (_ : ∀ y, 0 ≤ eval y N) (X : Vec R),
      response u i.val.1.val (unitCoord i b) t N X < -(t^2/2) * avg N ∧
      -(t^2/2) * avg N < 0 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (small_ray u (unitCoord i b)),
    mem_nhdsWithin_of_mem_nhds (strict_pressure u i b)] with t ht hi hs N hn h X
  have hsq := sq_pos_of_ne_zero (show t ≠ 0 from ht)
  obtain ⟨e,g⟩ := positive_weight hn h hs
  rw [response_eq u (TensorForm.forward_ne i.val.1.property) (unit_planar i b) hi]
  constructor
  · linarith only [mul_lt_mul_of_pos_left e hsq]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hsq)) g

/-- The threshold is uniform in both the shift and the nonzero
one-signed lapse. There is no assumption on their dependence on t. -/
theorem one_sign (i : ↥S) (b : Fin 2) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ (N : R), N ≠ 0 →
      ((∀ y, 0 ≤ eval y N) ∨ (∀ y, eval y N ≤ 0)) → ∀ (X : Vec R),
      response u i.val.1.val (unitCoord i b) t N X ≠ 0 := by
  filter_upwards [positive_lapse u i b,
    mem_nhdsWithin_of_mem_nhds (small_ray u (unitCoord i b))] with t ht hi N hn h X
  rcases h with h|h
  · exact ((ht N hn h X).1.trans (ht N hn h X).2).ne
  have ha := ht (-N) (neg_ne_zero.mpr hn) (fun y => by rw [map_neg]; exact neg_nonneg.mpr (h y)) X
  have he := (ha.1.trans ha.2).ne
  rw [response_eq u (TensorForm.forward_ne i.val.1.property) (unit_planar i b) hi,
    neg_mul N,map_neg,mul_neg,Ne,neg_eq_zero] at he
  rw [response_eq u (TensorForm.forward_ne i.val.1.property) (unit_planar i b) hi]
  exact he

#print axioms no_path
#print axioms positive_lapse
#print axioms one_sign
end ADM.Quantum.LatticeShear
