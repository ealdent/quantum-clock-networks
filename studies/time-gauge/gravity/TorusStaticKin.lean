import TorusStaticKinModes
import ChernNormTensor

/-! # Kinetic positivity at spatially constant positive metrics

The only negative contribution left by the divergence constraint is
bounded by one sixth of the squared spatial mean of the metric trace.
No Fourier assumption on the momentum tensor is imposed. -/
noncomputable section
namespace ADM.Quantum.TorusStaticKin
open TorusSpace Wheeler
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 850000

/-- Removing the pointwise pure trace leaves a nonnegative metric norm. -/
theorem trace_bound (z : Q) (B : Tensor R) :
    0 ≤ 6 * avg (kin (g z).q B B) + avg ((pair (g z).q B)^2) := by
  let P := (3:R) • B - pair (g z).q B • (g z).b
  have e : pair P (both (g z).q P) =
      9 * pair B (both (g z).q B) - 3 * (pair (g z).q B)^2 := by
    dsimp only [P]
    rw [both_sub,both_mul,both_mul,(g z).lower_inverse,sub_pair,scale_pair,scale_pair,
      pair_sub,pair_sub,pair_mul,pair_mul,pair_mul,pair_mul,
      pair_both _ (g z).b B (g z).sq,(g z).lower_inverse,pair_comm B (g z).q,
      pair_comm (g z).b (g z).q,(g z).trace_dim]
    ring
  have h : 0 ≤ avg ((6:ℝ) • kin (g z).q B B + (pair (g z).q B)^2) := by
    apply LatticeGauge.positive
    intro x
    have hP := Chern.metric_norm_nonneg z P x
    rw [e] at hP
    simp only [kin,map_add,map_smul,smul_eq_mul,map_sub,map_mul,map_pow,map_ofNat,
      show eval x (half R) = 1/2 from rfl] at hP ⊢
    linarith only [hP]
  rwa [map_add,map_smul,smul_eq_mul] at h

/-- Preserve the symmetric divergence constraint and exact kinetic energy
while reducing the trace to arbitrarily close to its constant mode. -/
theorem approximate_reduction (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (B : Tensor R) (hs : Sym B) (hd : divT chart B = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Tensor R, Sym A ∧ divT chart A = 0 ∧
      avg (kin (g z).q A A) = avg (kin (g z).q B B) ∧
      avg ((pair (g z).q A)^2) ≤ (avg (pair (g z).q B))^2 + ε := by
  obtain ⟨f,_,hf⟩ := approximate z hq (pair (g z).q B) he
  refine ⟨_,reduce_sym z hs f,reduce_div z hq hd f,reduce_kin z hq hd f,?_⟩
  rwa [reduce_trace]

theorem kinetic_lower_bound (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (B : Tensor R) (hs : Sym B) (hd : divT chart B = 0) :
    -(avg (pair (g z).q B))^2 / 6 ≤ avg (kin (g z).q B B) := by
  by_contra! h
  obtain ⟨A,_,_,e,t⟩ := approximate_reduction z hq B hs hd (sub_pos.mpr h)
  have b := trace_bound z A
  rw [e] at b
  linarith only [h,b,t]

theorem kinetic_nonneg (z : Q)
    (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (B : Tensor R) (hs : Sym B) (hd : divT chart B = 0)
    (ht : avg (pair (g z).q B) = 0) :
    0 ≤ avg (LatticeLift.kin (g z).q B B) := by
  have h := kinetic_lower_bound z hq B hs hd
  rwa [ht,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div] at h

#print axioms trace_bound
#print axioms approximate_reduction
#print axioms kinetic_lower_bound
#print axioms kinetic_nonneg
end ADM.Quantum.TorusStaticKin
