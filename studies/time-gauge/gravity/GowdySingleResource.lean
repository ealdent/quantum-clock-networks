import GowdySingleOccupation

/-! # Number scale of each active harmonic inside the global physical law -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation

theorem launch_test {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) {r : ℝ}
    (hr : 1 ≤ r) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) {c : ℝ}
    (h : HasSum (fun n : ℕ => F (2*n) * pairMass r n) c) :
    HasSum (fun w : Balanced => F (Circular.count (w.val i)) * launchMass S r w) c := by
  let g (p : ℕ × Balanced) :=
    F (2*p.1) * if p.2.val i = (p.1,p.1) then launchMass S r p.2 else 0
  have hg (n : ℕ) : HasSum (fun w : Balanced => g (n,w)) (F (2*n) * pairMass r n) :=
    (launch_marginal hi hr n).mul_left _
  have h₀ : 0 ≤ g := by
    intro p
    apply mul_nonneg (hF _)
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hs : Summable g := (summable_prod_of_nonneg h₀).mpr
    ⟨fun n => (hg n).summable,h.summable.congr (fun n => (hg n).tsum_eq.symm)⟩
  have hj : HasSum g c := by
    have ht := hs.hasSum
    rwa [←(ht.prod_fiberwise hg).unique h]
  have hk := (Equiv.prodComm Balanced ℕ).hasSum_iff.mpr hj
  refine hk.prod_fiberwise ?_
  intro w
  by_cases hw : launchMass S r w = 0
  · simp [g,hw]
    exact hasSum_zero
  let n := (w.val i).1
  have he : w.val i = (n,n) := Prod.ext rfl (launch_support S r w hw i).1.symm
  rw [he,show (Circular.count (n,n):ℝ) = 2*n by simp [Circular.count,two_mul] ]
  refine (hasSum_ite_eq n (F (2*n) * launchMass S r w)).congr_fun (fun m => ?_)
  by_cases hmn : n = m
  · subst m
    simp [g,he]
  simp [g,he,hmn,Ne.symm hmn]

theorem launch_second {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) {r : ℝ}
    (hr : 1 ≤ r) :
    HasSum (fun w : Balanced => (Circular.count (w.val i):ℝ)^2 * launchMass S r w)
      (r^4/4) :=
  launch_test hi hr (fun x => x^2) sq_nonneg (number_second hr)

theorem launch_concentration {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) {r : ℝ}
    (hr : 1 ≤ r) :
    ∃ e : ℝ, HasSum (fun w : Balanced =>
      ((Circular.count (w.val i):ℝ)/r^2-1/2)^2 * launchMass S r w) e ∧ e ≤ 1/r^2 := by
  obtain ⟨e,h,hb⟩ := number_concentration hr
  exact ⟨e,launch_test hi hr (fun x => (x/r^2-1/2)^2) (fun _ => sq_nonneg _) h,hb⟩

#print axioms launch_second
#print axioms launch_concentration

end ADM.Gowdy.Single
