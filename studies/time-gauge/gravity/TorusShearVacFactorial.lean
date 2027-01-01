import TorusShearVacSingular

/-! # A factorial lower envelope for actual normalized particle transitions -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

theorem weight_repeat (i : ι) (n : ℕ) :
    weight (Multiset.replicate n i) = Real.sqrt (n.factorial:ℝ) := by
  rw [Bargmann.weight,Finset.prod_eq_single_of_mem i (Finset.mem_univ _),Multiset.count_replicate_self]
  intro j _ hj
  simp [Multiset.count_replicate,hj.symm]

theorem entry_repeat (i : ι) (r : ℝ) (hf : ContDiffAt ℝ ∞ f (origin r)) (n : ℕ) :
    entry f r (Multiset.replicate n i) 0 =
      raw (i,true) (origin r) f n / (Real.sqrt (n.factorial:ℝ) : ℂ) := by
  have he : (Multiset.replicate n i).toList.Perm (List.replicate n i) :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have hp : (labels (Multiset.replicate n i) 0).Perm (List.replicate n (i,true)) := by
    simpa only [labels,Multiset.toList_zero,List.map_nil,List.append_nil,List.map_replicate]
      using he.map (fun j => (j,true))
  rw [entry,weight_repeat,weight_zero,Complex.ofReal_one,mul_one,jet_perm hp hf]
  rfl

theorem norm_entry (i : ι) (r : ℝ) (hf : ContDiffAt ℝ ∞ f (origin r))
    {R : ℝ} (hr : 0 < R) (n : ℕ) :
    ‖coef (i,true) (origin r) R f n‖ =
      ‖entry f r (Multiset.replicate n i) 0‖ * R^n / Real.sqrt (n.factorial:ℝ) := by
  rw [entry_repeat i r hf,coef,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,Complex.norm_natCast,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_mul_eq_mul_div,div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem convergence {a : ℕ → ℂ} {B : ℝ} (h : ∀ᶠ n : ℕ in atTop, n^3 * ‖a n‖ ≤ B) :
    Summable a ∧ Summable (fun n : ℕ => (n:ℂ) * a n) := by
  have hh (N : ℕ) (hn : 1 < N) : Summable (fun n : ℕ => B * (1/(n:ℝ)^N)) :=
    (Real.summable_one_div_nat_pow.mpr hn).mul_left B
  constructor
  · refine Summable.of_norm_bounded_eventually (hh 3 (by decide)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h,eventually_gt_atTop 0] with n hm hn
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact hm
  · refine Summable.of_norm_bounded_eventually (hh 2 (by decide)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h,eventually_gt_atTop 0] with n hm hn
    rw [norm_mul,Complex.norm_natCast,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hm

open TorusQuantum (globalMatrix chartAt)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width) (hc : c ≠ 0)

def particles (S : Finset Site) (n : ℕ) : Occ S := Multiset.replicate n (leg S)

def amplitude (S : Finset Site) (r : ℝ) (n : ℕ) : ℂ :=
  globalMatrix b ρ hc S r (particles S n) 0

/-- Infinitely often the normalized coefficient exceeds an arbitrary
multiple of sqrt(n!)/[n^3 (2ρ/d)^n]. -/
theorem factorial_growth (S : Finset Site) (r B : ℝ) :
    ∃ᶠ n : ℕ in atTop, B * Real.sqrt (n.factorial:ℝ) <
      (n:ℝ)^3 * (‖amplitude b ρ hc S r n‖ * turn b ρ ^ n) := by
  let u := chartAt hc S r
  have hu := u.near.self_of_nhds
  intro h
  apply singular b ρ u hu
  apply convergence (B:=B)
  filter_upwards [h] with n hn
  rw [norm_entry _ _ (TorusQuantum.kernel_origin_smooth b ρ u hu) (turn_pos b ρ),
    ← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n))]
  exact le_of_not_gt hn

#print axioms entry_repeat
#print axioms factorial_growth

end ADM.Quantum.TorusShearVac
