import TensorCubicQuadrature
import TensorCubicSeparation
import TensorCubicRays

/-! # The Einstein coefficient gives a physical lower bound independent of the clock readings -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

def family (n : ℕ) : Triad := (choose_modes n).choose

theorem family_freq (n : ℕ) : frequencies (family n) = base.dilate n :=
  (choose_modes n).choose_spec.2.2.2.1

theorem family_distinct : Function.Injective (fun n => (family n).support) := by
  intro n m h
  change (family n).support = (family m).support at h
  have a : (family n).a ∈ (family m).support := by rw [← h]; simp [Triad.support]
  have hn : (family n).a.1 = rayA n := (choose_modes n).choose_spec.1
  have hm := (choose_modes m).choose_spec
  simp only [Triad.support,Finset.mem_insert,Finset.mem_singleton] at a
  rcases a with e|e|e
  · exact a_injective (hn.symm.trans ((congrArg Prod.fst e).trans hm.1))
  · exact False.elim (ab n m (hn.symm.trans ((congrArg Prod.fst e).trans hm.2.1)))
  · exact False.elim (ad n m (hn.symm.trans ((congrArg Prod.fst e).trans hm.2.2.1)))

def lower : ℝ := (697/100)^2/8

theorem lower_pos : 0 < lower := by norm_num [lower]

theorem family_cost (n : ℕ) : lower ≤ ‖(V (family n):ℂ)‖^2/N n^4 := by
  have h : (697/100*N n^2)^2 ≤ 8 * V (family n)^2 :=
    (choose_modes n).choose_spec.2.2.2.2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,le_div_iff₀ (pow_pos (N_pos n) 4),lower]
  linarith

theorem no_selected (e : Catalog) (hc : c ≠ 0) (t : ℝ) :
    ¬ ∃ ψ : fixed e, ∀ g : Triad,
      ⟪g.excited e c t,ψ⟫_ℂ = G (frequencies g) c t * ⟪(g.excited e c t).val,forcing g e c t⟫_ℂ := by
  rintro ⟨ψ,h⟩
  apply single base hc lower_pos family_cost t
  refine (Triad.bessel e c t family family_distinct ψ).1.congr fun n => ?_
  rw [h,forcing_overlap _ _ hc,← family_freq,response,← G_product]
  congr 2
  ring

theorem only_one (e : Catalog) (hc : c ≠ 0) (b : Triad → ℝ → ℂ)
    (h : ∀ g t, HasDerivAt (b g)
      (Complex.I * size c t * ⟪(g.excited e c t).val,forcing g e c t⟫_ℂ) t) :
    Set.Subsingleton {t | ∃ ψ : fixed e, ∀ g, ⟪g.excited e c t,ψ⟫_ℂ = b g t} := by
  have k (n) : Weak (family n) e c (V (family n)) (b (family n)) := by
    intro t
    convert h (family n) t using 1
    rw [forcing_eq,inner_smul_right,← mul_assoc]
    rfl
  rintro t ⟨ψ,hψ⟩ s ⟨φ,hφ⟩
  exact at_most_one hc lower_pos family_cost family_distinct family_freq k
    (x := t) (y := s) ⟨ψ,fun n => hψ (family n)⟩ ⟨φ,fun n => hφ (family n)⟩

#print axioms family_freq
#print axioms family_distinct
#print axioms family_cost
#print axioms no_selected
#print axioms only_one

end ADM.Quantum.HJ.TensorCubic
