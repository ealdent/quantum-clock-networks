import LatticeChartPullback

/-! # The branch really passes through the prescribed de Sitter data -/
noncomputable section
namespace ADM.Quantum.LatticeChart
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
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem constant_entry {A : Tensor R} (h : ∀ v, A = shifted v A) (i j : I) :
    A i j = eval 0 (A i j) • (1:R) := by
  apply eval_ext
  intro x
  have e := congrArg (fun B : Tensor R => eval 0 (B i j)) (h x)
  simpa only [shifted,eval_translate,zero_add,map_smul,map_one,smul_eq_mul,mul_one] using e.symm

theorem delta_trace : pair (delta : Tensor R) delta = 3 := by
  rw [pair_delta]
  simp [diag,delta]

theorem Complement.isotropic {A : Tensor R} (ha : Complement A)
    (h : ∀ v, A = shifted v A) : ∃ b : ℝ, A = b • (delta : Tensor R) := by
  let b := eval 0 (pair delta A)/3
  have hs : Cut (b • (delta : Tensor R)) := by
    intro B _ ht _
    rw [pair_rate,pair_comm,ht,smul_zero,map_zero]
  have ht : pair delta A = translate 0 (pair delta (b • (delta : Tensor R))) := by
    rw [translate_zero,pair_rate,delta_trace]
    apply eval_ext
    intro x
    have he : eval x (pair delta A) = eval 0 (pair delta A) := by
      simp only [pair_delta,diag,map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        conv_lhs => rw [constant_entry h i i,map_smul,map_one,smul_eq_mul,mul_one]
    rw [he,map_smul,map_ofNat,smul_eq_mul]
    unfold b
    ring
  have hd : ∀ j, divT chart A j = translate 0 (divT chart (b • (delta : Tensor R)) j) := by
    intro j
    rw [translate_zero]
    have he (i : I) : chart.d i (A i j) = 0 := by
      rw [constant_entry h i j,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]
    simp [divT,he,delta,apply_ite]
  refine ⟨b,?_⟩
  rw [cut_unique hs ha.cut (sym_scale delta_sym b) ha.sym ht hd,shifted_scale,shifted_delta]

theorem Radius.tiny {D M : ℝ} (h : Radius D M) (hd : 0 ≤ D) : D*(2*M) < 2 := by
  have e := h.step
  unfold variationRate at e
  nlinarith [h.pos,mul_nonneg hd (sq_nonneg M)]

theorem flat_scalar {b a : ℝ} (h : scalarEq (flat 0) a (b • (delta : Tensor R)) = 0)
    (he : |a*b| < 2) : b = 0 := by
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  have e := congrArg (eval (0 : Point)) h
  simp only [scalarEq,flat_q,pair_rate,delta_trace,hw,one_mul,Metric.ric,HJ.origin_ricci,
    pair_zero,mul_zero,sub_zero,kin,delta_both,rate_pair,map_sub,map_smul,map_ofNat,map_mul,
    smul_eq_mul,map_zero,show eval 0 (half R) = 1/2 from rfl] at e
  have k : b * (2 + a*b) = 0 := by linarith
  exact (mul_eq_zero.mp k).resolve_right (by linarith [(abs_lt.mp he).1])

theorem orbit_background (v : Point) (r : ℝ) :
    action v ((r,0,0) : Input S) = (r,0,0) := by
  have e : orbit v (0 : Coord S) = 0 := by
    funext i b
    simp [orbit,LatticeCharge.rotate,extend]
  rw [action,e]

theorem Chart.zero_core {r : ℝ} (h : Inside s u.t ((r,0,0) : Input S)) :
    u.core (r,0,0) = flat 0 := by
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (flat 0),u.metric h,u.phi,flat_q]
  change pack (delta + field (0 : Coord S),0) = pack (delta,0)
  rw [field_zero,add_zero]

theorem Chart.zero_Z {r : ℝ} (h : Inside s u.t ((r,0,0) : Input S)) :
    u.Z (r,0,0) = 0 := by
  obtain ⟨b,hb⟩ := (u.complement (r,0,0)).isotropic (by
    intro v
    simpa only [orbit_background] using u.orbit_Z v h (by rw [orbit_background]; exact h))
  have he := u.scalar h
  rw [u.zero_core h,Chart.P,hb,field_zero,smul_zero,zero_add] at he
  have ha := u.bounds.factor.eval (bind s u.t (r,0,0)) 0
  rw [boxD,h.amount,map_smul,map_one,smul_eq_mul,mul_one] at ha
  have hz : |b| ≤ 2*u.M := by
    have ht : |eval 0 (u.Z (r,0,0) 0 0)| ≤ 2*u.M :=
      (u.regular.cost 0 0).eval (bind s u.t (r,0,0)) 0
    simpa [hb,delta,smul_eq_mul] using ht
  have hm : |((2/c)*Real.exp (-r))*b| < 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul ha hz (abs_nonneg _) u.bounds.factor.nonneg)
      (u.bounds.rad.tiny u.bounds.factor.nonneg)
  rw [hb,flat_scalar he hm,zero_smul]

theorem Chart.zero_P {r : ℝ} (h : Inside s u.t ((r,0,0) : Input S)) :
    u.P (r,0,0) = 0 := by rw [Chart.P,u.zero_Z h,field_zero,smul_zero,add_zero]

theorem Chart.zero_H {r : ℝ} (h : Inside s u.t ((r,0,0) : Input S)) :
    u.H (r,0,0) = 0 := by rw [u.coefficient h,Chart.scaleMomentum,u.zero_P h,pair_comm,
      pair_zero,map_zero,mul_zero,mul_zero]

#print axioms Chart.zero_Z
#print axioms Chart.zero_H
end ADM.Quantum.LatticeChart
