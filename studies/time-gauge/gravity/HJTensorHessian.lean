import HJTensorGeometry

/-!
# The integrated potential Hessian on gravitational modes

The first variation at unit lapse and zero scalar is the Ricci tensor
contracted with the trace-adjusted raised test. At the flat origin the
Ricci tensor vanishes, so only its derivative contributes. Every packed
field is retained as a test, including its independent scalar component.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem curvature_jet (z : Q) (v : Fields J) :
    (region.prolong z v).tensor (ricci region.space metric.G) =
      jetT (ricci chart (g z).G)
        (ricciChange chart (g z).G ((g z).change
          (both (g z).b (unpack (project region.flip v)).1))) := by
  have hq := metric_prolongation z v
  have hb := (region.prolong z v).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z v).connection_j metric (g z)
    (both_sym _ (project_sym v)) hq hb
  rw [Prolong.ricci_j, hc, ricci_variation _ _ (g z).torsion]

private theorem curvature_read (z : Q) (i j : I) :
    region.read z (ricci region.space metric.G i j) = ricci chart (g z).G i j :=
  congrArg Prod.fst (congrFun (congrFun (curvature_jet z 0) i) j)

private def factor {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}
    (G : Metric C) (w : Tensor A) : Tensor A :=
  let W := both G.b w
  G.v • (W - (half A * pair G.q W) • G.b)

private def coeff (w : Tensor R) := factor metric (fun i j => region.constant (w i j))

private def response (w : Tensor R) : L := pair (coeff w) (ricci region.space metric.G)

private theorem coeff_read (z : Q) (w : Tensor R) (i j : I) :
    region.read z (coeff w i j) = factor (g z) w i j := by
  have e : region.read z (half L) = half R := (region.read z).commutes _
  simp only [coeff, factor, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, pair, both,
    map_mul, map_sub, map_sum, read_q, read_b, read_v, Region.read_const, e]

private theorem response_read (z : Q) (w : Tensor R) :
    region.read z (response w) = pair (factor (g z) w) (ricci chart (g z).G) := by
  simp only [response, pair, map_sum, map_mul, coeff_read, curvature_read]

private theorem factor_pair {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}
    (G : Metric C) (w r : Tensor A) :
    pair (factor G w) r =
      G.v * (pair (both G.b w) r - half A * pair G.q (both G.b w) * pair G.b r) := by
  rw [factor, scale_pair, pair_comm (_ - _), pair_sub, pair_mul,
    pair_comm r (both _ _), pair_comm r G.b]

private theorem metric_first (z : Q) (hz : phi z = 0) (w : Fields J) :
    pairing (region.mom z (U 1)) w =
      avg (region.read z (response (unpack (project region.flip w)).1)) := by
  have h₁ : grad chart 1 = 0 := funext fun _ => Derivation.map_one_eq_zero _
  have h₀ : grad chart 0 = 0 := funext fun _ => map_zero _
  have hd (X : Vec R) : dot 0 X = 0 := by simp [dot]
  have he (X : Vec R) : dot X 0 = 0 := by rw [dot_comm, hd]
  have ha : applyVec (g z).b 0 = 0 := by funext i; simp [applyVec]
  have ho : outer (0 : Vec R) 0 = 0 := by funext i j; simp [outer]
  change pairing (region.mom z (potentialDensity (.const 0) 0 1)) w = _
  rw [derivative_potential, response_read, factor_pair]
  simp only [Metric.dPotential, h₁, hd, Metric.potentialLocal, Metric.dv, Metric.ric,
    Metric.normGrad, Interaction.state, Interaction.const, constR, map_zero, hz, h₀,
    ha, ho, he, pair_zero, mul_zero, zero_mul, zero_add, add_zero, one_mul, sub_zero,
    integral]
  congr 1
  ring

variable {h : Tensor R}

private theorem response_velocity (hs : Sym h) (w : Tensor R) :
    region.velocity (flat 0) (response w) (pack (h,0)) =
      pair (factor (g (flat 0)) w)
        (ricciChange chart (g (flat 0)).G ((g (flat 0)).change h)) := by
  let P := region.prolong (flat 0) (pack (h,0))
  have hf := P.tensor_eq (coeff w) (factor (g (flat 0)) w) (coeff_read (flat 0) w)
  have hr := curvature_jet (flat 0) (pack (h,0))
  rw [project_pack _ hs, unpack_pack, origin_inverse, delta_both, origin_ricci] at hr
  have hp := P.pair_j (coeff w) (ricci region.space metric.G)
  rw [hf, hr, jetPair_eq, pair_zero, pair_zero, zero_add] at hp
  unfold P at hp
  rw [Region.prolong_apply] at hp
  exact (Prod.mk.inj hp).2

private theorem phi_metric_line (hs : Sym h) (t : ℝ) :
    phi (region.move (flat 0) (pack (h,0)) t) = 0 := by
  rw [Region.move]
  split
  · simp only [project_pack (h,0) hs]
    change (0 : R) + t • (0 : R) = 0
    rw [smul_zero, add_zero]
  · rfl

theorem U_hess_metric_test (hs : Sym h) (w : Fields J) :
    pairing (region.hess (flat 0) (U 1) (pack (h,0))) w =
      avg (pair (factor (g (flat 0)) (unpack (project region.flip w)).1)
        (ricciChange chart (g (flat 0)).G ((g (flat 0)).change h))) := by
  have d := region.second_var (flat 0) (U 1) (pack (h,0)) w
  have e (t : ℝ) := metric_first _ (phi_metric_line hs t) w
  simp_rw [e] at d
  rw [← response_velocity hs]
  exact d.unique (region.jet (flat 0) _ (pack (h,0))).base.average

private theorem paired (hs : Sym h) (ht : pair delta h = 0) (a : ℝ) (w : Fields J) :
    avg (pair (factor (g (flat 0)) (unpack (project region.flip w)).1) (a • h)) =
      a * pairing (pack (h,0)) w := by
  have e (x : Tensor R) : pair x (a • h) = a • pair x h := by
    simp only [pair, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  rw [factor_pair, origin_volume, origin_inverse, delta_both, e, e, ht, smul_zero,
    mul_zero, sub_zero, one_mul, map_smul, smul_eq_mul, pair_comm]
  have eq := pairing_project region (pack (h,0)) w
  rw [project_pack _ hs, pairing_unpack _ (project region.flip w), unpack_pack,
    Symbol.test, Symbol.contract, zero_mul, add_zero] at eq
  rw [eq]
  rfl

theorem U_hess_transverse (hs : Sym h) (ht : pair delta h = 0) (hd : divT chart h = 0)
    {a : ℝ} (he : ∀ i j, ∑ k, chart.d k (chart.d k (h i j)) = -a • h i j) :
    region.hess (flat 0) (U 1) (pack (h,0)) = (a/2) • pack (h,0) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply,
    smul_eq_mul, U_hess_metric_test hs, ricci_eigen hs ht hd he, paired hs ht]

#print axioms U_hess_metric_test
#print axioms U_hess_transverse
end ADM.Quantum.HJ
