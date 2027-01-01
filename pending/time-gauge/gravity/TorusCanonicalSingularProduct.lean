import TorusCanonicalSingularBase

/-! A finite product estimate from disjoint occupation comparisons. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

variable {p : AllOcc → ℝ} {b : ℝ}

/-- A necessary local condition on the full occupation law. -/
def Compares (s c : ℝ) (i : Site) (p : AllOcc → ℝ) : Prop :=
  ∀ μ ∈ quiet {i}, price s c i * p μ ≤ p (left i ::ₘ right i ::ₘ μ)

private theorem vacant_sum (S : Finset Site) (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b) :
    HasSum (fun μ => if μ ∈ quiet S then p μ else 0) (vacancy S p) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ hp.summable <;> intro μ <;> split
  · exact hn μ
  · exact le_rfl
  · exact le_rfl
  · exact hn μ

private theorem sum_injection {u v : AllOcc → ℝ} {a b : ℝ} (hu : HasSum u a)
    (hv : HasSum v b) (hn : ∀ μ, 0 ≤ v μ) (f : AllOcc → AllOcc)
    (hf : Function.Injective f) (h : ∀ μ, u μ ≤ v (f μ)) : a ≤ b := by
  refine le_of_tendsto hu (Eventually.of_forall fun S => ?_)
  calc
    ∑ μ ∈ S, u μ ≤ ∑ μ ∈ S, v (f μ) := Finset.sum_le_sum fun μ _ => h μ
    _ = ∑ ν ∈ S.image f, v ν := (Finset.sum_image hf.injOn).symm
    _ ≤ b := hv.tsum_eq ▸ hv.summable.sum_le_tsum _ (fun μ _ => hn μ)

private theorem insert_step (hi : i ∉ S) (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b)
    (h : Compares s c i p) :
    (1 + price s c i) * vacancy (insert i S) p ≤ vacancy S p := by
  have hv := vacant_sum (insert i S) hn hp
  have ht := (vacant_sum S hn hp).sub hv
  have hpos (μ : AllOcc) :
      0 ≤ (if μ ∈ quiet S then p μ else 0) -
        (if μ ∈ quiet (insert i S) then p μ else 0) := by
    split_ifs with h₁ h₂ h₂
    · exact sub_nonneg.mpr le_rfl
    · simpa using hn μ
    · exact False.elim (h₁ (fun j hj => h₂ j (Finset.mem_insert_of_mem hj)))
    · simp
  rw [add_mul,one_mul,add_comm,←le_sub_iff_add_le]
  refine sum_injection (hv.mul_left (price s c i)) ht hpos
    (fun μ => left i ::ₘ right i ::ₘ μ) (by intro μ ν he; simpa using he) ?_
  intro μ
  by_cases hμ : μ ∈ quiet (insert i S)
  · have h₁ : left i ::ₘ right i ::ₘ μ ∈ quiet S := by
      intro j hj b
      have hj' : j ≠ i := by exact fun he => hi (he ▸ hj)
      simp [left,right,hj',hμ j (Finset.mem_insert_of_mem hj) b]
    have h₂ : left i ::ₘ right i ::ₘ μ ∉ quiet (insert i S) :=
      fun hh => hh i (Finset.mem_insert_self _ _) true (Multiset.mem_cons_self _ _)
    have h₃ : μ ∈ quiet {i} := by
      intro j hj
      exact hμ j (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hj)))
    simpa only [if_pos hμ,if_pos h₁,if_neg h₂,sub_zero] using h μ h₃
  simp only [if_neg hμ,mul_zero]
  exact hpos _

/-- The sites need not be statistically independent. The occupation comparison
must hold on each fixed spectator configuration. -/
theorem product_bound (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b)
    (h : ∀ i ∈ S, Compares s c i p) :
    (∏ i ∈ S, (1 + price s c i)) * vacancy S p ≤ b := by
  induction S using Finset.induction_on with
  | empty => simp [vacancy,quiet,hp.tsum_eq]
  | @insert i S hi ih =>
    have ha : 0 ≤ ∏ j ∈ S, (1 + price s c j) :=
      Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (price_pos _ _ _).le
    rw [Finset.prod_insert hi,mul_comm (1 + price _ _ _),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (insert_step hi hn hp
      (h i (Finset.mem_insert_self _ _))) ha).trans
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))


theorem vector_bound (hc : c ≠ 0) (h : Calibrated s c A t U) (hs : S ⊆ A)
    {v : ↥neutral} (hv : regular v.val) (he : ∀ i ∈ S, ∀ μ, left i ∈ μ → v.val μ = 0) :
    (∏ i ∈ S, (1 + price s c i)) * ‖clear S (h.good.restrict v)‖^2 ≤ ‖v‖^2 := by
  rw [←Singular.vector_vacancy,Admissible.restrict_apply]
  have hm := fock_mass (U v.val)
  rw [U.norm_map] at hm
  exact product_bound (fun _ => sq_nonneg _) hm
    (fun i hi => prepared hc h.good (h.rows _ (hs hi)) hv (he i hi))

#print axioms vector_bound
#print axioms product_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
