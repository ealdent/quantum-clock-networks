import GowdyCrossLimit

/-! # Existence on invariant closed sets of continuous periodic profiles -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}
open MeasureTheory
open scoped Interval
variable {f : Profile} {t : ℝ}

variable {P : Bundle → Prop} {F H : Bundle → Bundle}

structure Invariant (l r : ℝ) (P : Bundle → Prop) (H : Bundle → Bundle) : Prop where
  strip : ∀ u, P u → OnStrip u l r
  image : ∀ u, P u → P (H u)
  closed : ∀ z y, (∀ n, P (z n)) → Converges l r z y → P y

theorem iterate_limit (h : Invariant l r P H) (h0 : P u)
    (hc : ∀ {v w D}, P v → P w → 0 ≤ D → Near l r s K D v w →
      Near l r s K (D/2) (H v) (H w)) :
    ∃ y, P y ∧ ∀ i t x, t ∈ Icc l r → H y i (t,x) = y i (t,x) := by
  let z := fun n : ℕ => H^[n] u
  have hs (n : ℕ) : z (n+1) = H (z n) := Function.iterate_succ_apply' H n u
  have hp (n : ℕ) : P (z n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs]; exact h.image _ ih
  obtain ⟨D,hd,hD⟩ := ((h.strip _ (hp 0)).sub (h.strip _ (hp 1))).bounded
  have hg (n : ℕ) : Near l r s K (D*(1/2:ℝ)^n) (z n) (z (n+1)) := by
    induction n with
    | zero =>
      intro i t x ht
      rw [pow_zero,mul_one]
      exact (hD i t x ht).trans (le_mul_of_one_le_right hd (envelope_one _ _ _))
    | succ n ih =>
      rw [hs (n+1), hs n, show D*(1/2:ℝ)^(n+1) = D*(1/2:ℝ)^n/2 by ring]
      have hh := hc (hp n) (hp (n+1)) (D := D*(1/2:ℝ)^n) (by positivity) ih
      rw [hs n] at hh
      exact hh
  obtain ⟨y,hy,htail⟩ := near_limit hd hg
  have py := h.closed z y hp hy
  refine ⟨y,py,?_⟩
  intro i t x ht
  have hlim := ((half_limit (2*D)).div_const (2:ℝ)).mul_const (envelope K s t)
  simp only [zero_div,zero_mul] at hlim
  have hc' (n : ℕ) : |z (n+1) i (t,x)-H y i (t,x)| ≤
      (2*D * (1/2:ℝ)^n)/2 * envelope K s t := by
    rw [hs n]
    exact hc (hp n) py (by positivity) (htail n) i t x ht
  have hy' : Tendsto (fun n : ℕ => z (n+1) i (t,x)) atTop (𝓝 (y i (t,x))) :=
    (hy.point i ht x).comp (tendsto_add_atTop_nat 1)
  exact ((sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
    (hy'.sub_const (H y i (t,x))).abs hlim (Eventually.of_forall hc'))))).symm

theorem picard (hs : s ∈ Icc l r) (h0 : P u)
    (h : Invariant l r P (update l r s f F))
    (hF : ∀ y, P y → OnStrip (F y) l r) (hK : OnValues l r K P F) :
    ∃ y, P y ∧ Along y (F y) l r ∧ Starts y s f := by
  obtain ⟨y,hy,he⟩ := iterate_limit (s := s) (K := K) h h0
    (fun hv hw hd hn => contraction hs hF hK hv hw hd hn f)
  let z := update l r s f F y
  have hz : P z := h.image y hy
  refine ⟨z,hz,?_,solveLine_starts f (F y)⟩
  intro i t x ht
  have hf := hK z y hz hy i t x 0 ht (fun j => by
    change |update l r s f F y j (t,x) - y j (t,x)| ≤ 0
    simp [he _ t x ht])
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hf
  rw [hf]
  exact solveLine_along f (hF y hy) i t x ht

#print axioms iterate_limit
#print axioms picard

end ADM.Gowdy.Cross.Char
