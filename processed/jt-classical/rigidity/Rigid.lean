import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/- Sections are geometric labels. All operators are pulled back to one
   space of solutions. No time parameter or prepared memory is used. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Rigid

section Projections
variable {R : Type*} [Ring R]

theorem disagreement (p q : R) (hq : q*q=q) :
    p*(1-q)*p + (1-p)*q*(1-p) = (p-q)*(p-q) := by
  calc
    _ = p*p-p*q-q*p+q := by noncomm_ring
    _ = p*p-p*q-q*p+q*q := by rw [hq]
    _ = _ := by noncomm_ring

theorem symmetric (p q : R) : (p-q)*(p-q) = (q-p)*(q-p) := by noncomm_ring

theorem cubic (p q : R) (hp : p*p=p) (hq : q*q=q) (h : p*q=q*p) :
    (p-q)*(p-q)*(p-q) = p-q := by
  have a : (p-q)*(p-q) = p-p*q-q*p+q := by
    calc
      _ = p*p-p*q-q*p+q*q := by noncomm_ring
      _ = _ := by rw [hp,hq]
  rw [a]
  have b : p*q*p=p*q := by rw [mul_assoc,← h,← mul_assoc,hp]
  have c : q*p*q=q*p := by rw [mul_assoc,h,← mul_assoc,hq]
  calc
    _ = p*p-p*q*p-q*(p*p)+q*p-(p*q-p*(q*q)-q*p*q+q*q) := by noncomm_ring
    _ = _ := by rw [b,c,hp,hq,h]; abel

end Projections

theorem gap {R : Type*} [NormedRing R] (p q : R) (hp : p*p=p) (hq : q*q=q)
    (comm : p*q=q*p) (hn : ‖p-q‖ < 1) : p=q := by
  by_contra h
  have h0 := norm_sub_pos_iff.mpr h
  have z := norm_mul_le ((p-q)*(p-q)) (p-q)
  rw [cubic p q hp hq comm] at z
  have h1 := norm_mul_le (p-q) (p-q)
  have h2 : ‖(p-q)*(p-q)‖ < 1 := by nlinarith
  nlinarith

/-- A classically compatible family even locally near a single section
    must be the same sharp projector over the entire analytic branch. -/
theorem classical {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {I : Set ℝ} (hI : IsPreconnected I) {c : ℝ} (hc : c ∈ I)
    {p : ℝ → R} (ha : AnalyticOnNhd ℝ p I) (h0 : p c * p c = p c)
    (hl : ∀ᶠ x in 𝓝 c, p x * p x = p x ∧ p x * p c = p c * p x) :
    EqOn p (fun _ => p c) I := by
  have cont := (ha c hc).continuousAt
  have h : ∀ᶠ x in 𝓝 c, ‖p x - p c‖ < 1 := by
    simp_rw [← dist_eq_norm]
    exact (Metric.tendsto_nhds.mp cont 1 (by norm_num))
  apply ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hI hc
  filter_upwards [hl,h] with x hx hn
  exact gap (p x) (p c) hx.1 h0 hx.2 hn

/-- The weaker state-dependent criterion needs only an accumulation point.
    D may be the two-section disagreement probability for one old state. -/
theorem stable {I : Set ℝ} (hI : IsPreconnected I) {s : ℝ} (hs : s ∈ I)
    {D : ℝ → ℝ} (ha : AnalyticOnNhd ℝ D I)
    (h : s ∈ closure ({x | D x = 0} \ {s}))
    (r : ℝ) (hr : r ∈ I) : D r = 0 :=
  ha.eqOn_zero_of_preconnected_of_mem_closure hI hs h hr

/-- Equal input biases and repeatability in both candidate states
    rule out the appearance of any new discrimination advantage. -/
theorem noNewBias {I : Set ℝ} (hI : IsPreconnected I) {s : ℝ} (hs : s ∈ I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (D p : Bool → ℝ → ℝ)
    (an : ∀ i, AnalyticOnNhd ℝ (D i) I)
    (st : ∀ i, s ∈ closure ({x | D i x = 0} \ {s}))
    (bound : ∀ i x, x ∈ I → (p i x - p i s)^2 ≤ D i x)
    (input : p true a = p false a) : p true b = p false b := by
  have e (i : Bool) (x : ℝ) (hx : x ∈ I) : p i x = p i s := by
    have h := bound i x hx
    rw [stable hI hs (an i) (st i) x hx] at h
    nlinarith
  rw [e true a ha,e false a ha] at input
  rw [e true b hb,e false b hb,input]

/-- A compact return law has no nontrivial uniform tail advantage.
    A fixed N is the number of returns used in the tail property.
    Every orbit value is again approached within that tail. -/
theorem returnBound {G : Type*} [Group G] [TopologicalSpace G] [FirstCountableTopology G]
    [IsTopologicalGroup G] [CompactSpace G]
    (g : G) (F : G → ℝ) (hF : Continuous F) (N m : ℕ) (b : ℝ)
    (tail : ∀ n ≥ N, F (g^n) ≤ b) : F (g^m) ≤ b := by
  obtain ⟨y, k, hk, ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => g^n)
  have lim := hF.continuousAt.tendsto.comp
    (((ht.comp (tendsto_add_atTop_nat N)).div' ht).const_mul (g^m))
  simp only [div_eq_mul_inv,mul_inv_cancel,mul_one] at lim
  apply le_of_tendsto lim
  refine Eventually.of_forall fun n => ?_
  change F (g^m * (g^(k (n+N)) * (g^(k n))⁻¹)) ≤ b
  have hn (t : ℕ) : k n + t ≤ k (n+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht := hk (Nat.lt_succ_self (n+t))
      rw [← Nat.add_assoc n t 1]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ht)
  have h := hn N
  rw [← pow_sub g (show k n ≤ k (n+N) by omega), ← pow_add]
  exact tail _ (by omega)

#print axioms disagreement
#print axioms symmetric
#print axioms cubic
#print axioms gap
#print axioms classical
#print axioms stable
#print axioms noNewBias
#print axioms returnBound
end Rigid
