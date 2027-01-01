import DeSitterWickEntry

/-! # Bounds on the occupied frequencies

The excitation energy here is the sum of the frequencies of occupied
oscillators counted with multiplicity, used as a domain weight. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

def degree (n : Level) : ℕ := n.1 + n.2

def energy (e : Catalog) (w : Pattern) : ℝ :=
  ∑ i ∈ w.support, (degree (w i):ℝ) * siteK (e i)

theorem site_ge (x : Site) : 1 ≤ siteK x := TensorForm.K_ge_one (idx x 0)

variable (e : Catalog) (w : Pattern)

theorem energy_nonneg : 0 ≤ energy e w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (siteK_pos _).le

theorem energy_extend (s : Finset ℕ) (hs : w.support ⊆ s) :
    energy e w = ∑ i ∈ s, (degree (w i):ℝ) * siteK (e i) := by
  refine Finset.sum_subset hs fun i _ hi => ?_
  simp [degree,Finsupp.notMem_support_iff.mp hi]

theorem single_energy (i : ℕ) : (degree (w i):ℝ) * siteK (e i) ≤ energy e w := by
  rw [energy_extend e w (insert i w.support) (Finset.subset_insert _ _)]
  exact Finset.single_le_sum (f := fun n => (degree (w n):ℝ) * siteK (e n))
    (fun _ _ => mul_nonneg (by positivity) (siteK_pos _).le) (Finset.mem_insert_self _ _)

theorem degree_le (i : ℕ) : (degree (w i):ℝ) ≤ energy e w := by
  refine le_trans ?_ (single_energy e w i)
  exact le_mul_of_one_le_right (by positivity) (site_ge _)

theorem root_le (q up : Bool) (i : ℕ) : root q up (w i) ≤ 1 + energy e w := by
  have h : count q up (w i) ≤ 1 + degree (w i) := by
    cases q <;> cases up <;> simp [degree,count] <;> omega
  have t : (count q up (w i) : ℝ) ≤ 1 + degree (w i) := by exact_mod_cast h
  have he := energy_nonneg e w
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [degree_le e w i]⟩

theorem loss_one (x : Site) (q up : Bool) (h : root q up (w (e.symm x)) ≠ 0) :
    (if up then 0 else siteK x) ≤ energy e w := by
  cases up with
  | true => exact energy_nonneg e w
  | false =>
    have h' := root_positive h
    have hh : 1 ≤ degree (w (e.symm x)) := by
      cases q <;> simp [degree,count] at * <;> omega
    have hs := single_energy e w (e.symm x)
    rw [e.apply_symm_apply] at hs
    exact le_trans (le_mul_of_one_le_left (siteK_pos x).le (by exact_mod_cast hh)) hs

variable (g : Triad) (q : Bool) (j : Signs)

theorem loss_bound (h : ladder e g q j w ≠ 0) : loss g j ≤ 3 * energy e w := by
  obtain ⟨h₁,h₂,h₃⟩ := (live _ _ _ _ _).mp h
  rw [loss,show 3 * energy e w = energy e w + energy e w + energy e w by ring]
  exact add_le_add (add_le_add (loss_one e w g.a q _ h₁) (loss_one e w g.b q _ h₂))
    (loss_one e w g.d (!q) _ h₃)

theorem ladder_nonneg : 0 ≤ ladder e g q j w := by unfold ladder root; positivity

theorem ladder_le : ladder e g q j w ≤ (1 + energy e w)^3 := by
  rw [ladder,pow_succ,pow_two]
  have h := energy_nonneg e w
  exact mul_le_mul
    (mul_le_mul (root_le e w q _ _) (root_le e w q _ _) (Real.sqrt_nonneg _) (by positivity))
    (root_le e w (!q) _ _) (Real.sqrt_nonneg _) (by positivity)

theorem degree_jump (x : Level) (up : Bool) (h : root q up x ≠ 0) :
    (degree (gain q up x):ℝ) = degree x + (if up then 1 else -1) := by
  have t := root_positive h
  have he : (degree (gain q up x):ℤ) = degree x + (if up then 1 else -1) := by
    cases q <;> cases up <;> simp [degree,gain,count] at * <;> omega
  exact_mod_cast he

theorem energy_jump (i : ℕ) (up : Bool) (h : root q up (w i) ≠ 0) :
    energy e (jump i q up w) = energy e w + (if up then 1 else -1) * siteK (e i) := by
  let s := insert i (w.support ∪ (jump i q up w).support)
  have hw : w.support ⊆ s := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hj : (jump i q up w).support ⊆ s := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hi : i ∈ s := Finset.mem_insert_self _ _
  rw [energy_extend e _ s hj,energy_extend e w s hw,← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase s (fun n => (degree (w n):ℝ) * siteK (e n)) hi,
    jump_here,degree_jump _ _ _ h]
  have t : ∑ k ∈ s.erase i, (degree (jump i q up w k):ℝ) * siteK (e k) =
      ∑ k ∈ s.erase i, (degree (w k):ℝ) * siteK (e k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [jump_away (Finset.mem_erase.mp hk).1]
  rw [t]; ring

theorem energy_target (h : ladder e g q j w ≠ 0) :
    energy e (target e g q j w) = energy e w + Burst.sumK g - 2 * loss g j := by
  obtain ⟨hi,hj,hl⟩ := (live _ _ _ _ _).mp h
  have hj' : root q j.2.1 (jump (g.i e) q j.1 w (g.j e)) ≠ 0 := by
    rw [jump_away (g.ij e).symm]; exact hj
  have hl' : root (!q) j.2.2 (jump (g.j e) q j.2.1 (jump (g.i e) q j.1 w) (g.l e)) ≠ 0 := by
    rw [jump_away (g.jl e).symm,jump_away (g.il e).symm]; exact hl
  rw [target,energy_jump _ _ _ _ _ hl',energy_jump _ _ _ _ _ hj',energy_jump _ _ _ _ _ hi]
  simp only [Triad.i,Triad.j,Triad.l,e.apply_symm_apply,Burst.sumK,loss]
  split_ifs <;> ring

#print axioms loss_bound
#print axioms ladder_le
#print axioms energy_target
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
