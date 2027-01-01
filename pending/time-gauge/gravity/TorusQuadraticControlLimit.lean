import TorusQuadraticControlModulus

/-! # Time-independent control in the limiting algebra -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Control
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)
open Bernstein (blend instBlend node cost)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ}


variable (w : Window u a) {F : Reading a → instruments}

/-- The three contributions are the pointer residual, the variation of the
target in one bin, and the probability of landing outside those bins. -/
theorem estimate (hp : ∀ z, Supported A (F z).val) (hb : ∀ z, ‖(F z).val‖ ≤ 1)
    (hm : Disjoint A (Pair.band m)) (hn : 0 < n)
    (he : 0 ≤ ε) (hd : 0 < δ) {M : ℝ} {x : ↥neutral} (hx : ‖x‖ ≤ M)
    (t : Reading a) (hnear : ∀ y : ℝ, |y - signal t.val| < δ →
      ‖(dynamics w (origin w) t (F (decoder w y))).val x -
        (dynamics w (origin w) t (F t)).val x‖ ≤ ε) :
    ‖(dynamics w (origin w) t (detector w F n m)).val x -
      (dynamics w (origin w) t (F t)).val x‖ ≤
      Bernstein.cost n * ‖(dynamics w (origin w) t (Pointer.read m)).val x - (signal t.val:ℂ) • x‖ +
        (ε + (2*M/δ^2)/n) := by
  have hM := (norm_nonneg x).trans hx
  have hv (z : Reading a) : ‖(dynamics w (origin w) t (F z)).val‖ ≤ 1 :=
    (dynamics_norm w _ _ (F z)).trans_le (hb z)
  have hz (z : Reading a) : ‖(dynamics w (origin w) t (F z)).val x‖ ≤ M :=
    ((dynamics w (origin w) t (F z)).val.le_of_opNorm_le (hv z) x).trans
      ((one_mul _).le.trans hx)
  have hy := Pointer.signal_norm t
  rw [Complex.norm_real,Real.norm_eq_abs] at hy
  rw [detector_dynamics]
  refine Bernstein.blend_estimate (Pointer.norm_evolved w m _ t)
    (fun _ => hv _) (fun _ => detector_commute w hp hm _ _ _) hy hn he hd (by positivity) ?_
    (fun k => hnear (node n k))
  intro k
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hz _) (hz _))

variable {ι : Type} [TopologicalSpace ι] [CompactSpace ι]
  {G : ι → Reading a → instruments}

/-- Joint uniformity over a compact family in the strong topology. Both
thresholds are chosen before the unknown reading. -/
theorem family_limit (hp : ∀ i t, Supported A (G i t).val)
    (hb : ∀ i t, ‖(G i t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun z : ι × Reading a => (G z.1 z.2).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ i, ∀ x ∈ K, ∀ t : Reading a,
      ‖(dynamics w (origin w) t (detector w (G i) n m)).val x -
        (dynamics w (origin w) t (G i t)).val x‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hnear⟩ := family_modulus w hp hb hc hK he'
  have ht : Tendsto (fun n : ℕ => 2*M/δ^2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds he')] with n hn htail
  have hcost : 0 < Bernstein.cost n + 1 := add_pos_of_nonneg_of_pos (Bernstein.cost_nonneg n) one_pos
  filter_upwards [Pointer.far A,Pointer.read_uniform w hK (div_pos he' hcost)]
    with m hm hread i x hx t
  have hptr := (lt_div_iff₀' hcost).mp (hread x hx t)
  refine (estimate w (hp i) (hb i) hm.1 hn he'.le hδ (show ‖x‖ ≤ M from hM x hx) t (hnear i x hx t)).trans_lt ?_
  have hsmall := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)).trans_lt hptr
  linarith only [htail,hsmall]

theorem limit (hp : ∀ t, Supported A (F t).val) (hb : ∀ t, ‖(F t).val‖ ≤ 1)
    (hc : ∀ x : ↥neutral, Continuous (fun t => (F t).val x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, ∀ t : Reading a,
      ‖(dynamics w (origin w) t (detector w F n m)).val x -
        (dynamics w (origin w) t (F t)).val x‖ < ε := by
  filter_upwards [family_limit w (G:=fun _ : Unit => F) (fun _ => hp) (fun _ => hb)
      (fun x => (hc x).comp continuous_snd) hK he] with n hn
  filter_upwards [hn] with m hm
  exact hm ()

#print axioms estimate
#print axioms family_limit
#print axioms limit
end ADM.Quantum.Osgood.Quadratic.Control
