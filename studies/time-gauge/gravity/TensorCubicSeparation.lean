import TensorCubicCost

/-! # No choice of initial conditions makes two different slices square summable -/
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

variable (T : Triple) {v : ℕ → ℂ} {d s t : ℝ}

theorem single (hc : c ≠ 0) (hd : 0 < d) (hv : ∀ n, d ≤ ‖v n‖^2 / N n^4) (t : ℝ) :
    ¬ Summable (fun n => ‖response c (T.dilate n) (v n) t‖^2) :=
  obstruction T hc hd hv (envelope_pos T hc t) (weight_limit T hc t) (fun _ => le_rfl)

theorem different (hc : c ≠ 0) (hd : 0 < d) (hv : ∀ n, d ≤ ‖v n‖^2 / N n^4) (hne : t ≠ s) :
    ¬ Summable (fun n =>
      ‖response c (T.dilate n) (v n) t - response c (T.dilate n) (v n) s‖^2) := by
  have h := (envelope_injective T hc).ne hne
  simp_rw [response,← mul_sub]
  refine obstruction T hc hd hv (abs_pos.mpr (sub_ne_zero.mpr h))
    ((weight_limit T hc t).sub (weight_limit T hc s)).abs fun n => ?_
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (N n))]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)

def Represented (g : ℕ → Triad) (e : Catalog) (c : ℝ) (b : ℕ → ℝ → ℂ) (t : ℝ) :=
  ∃ ψ : fixed e, ∀ n, ⟪(g n).excited e c t,ψ⟫_ℂ = b n t

variable {T} {g : ℕ → Triad} {e : Catalog} {b : ℕ → ℝ → ℂ}

theorem Represented.summable (h : Represented g e c b t)
    (hi : Function.Injective (fun n => (g n).support)) : Summable (fun n => ‖b n t‖^2) := by
  obtain ⟨ψ,hψ⟩ := h
  exact (Triad.bessel e c t g hi ψ).1.congr fun n => by rw [hψ]

theorem Represented.difference (ht : Represented g e c b t) (hs : Represented g e c b s) :
    Represented g e c (fun n r => b n r - b n s) t := by
  obtain ⟨ψ,hψ⟩ := ht
  obtain ⟨φ,hφ⟩ := hs
  refine ⟨ψ - evolution e c s t φ,fun n => ?_⟩
  rw [inner_sub_right,hψ,← (g n).evolves e c t s,LinearIsometryEquiv.inner_map_map,hφ]

theorem at_most_one (hc : c ≠ 0) (hd : 0 < d) (hv : ∀ n, d ≤ ‖v n‖^2 / N n^4)
    (hi : Function.Injective (fun n => (g n).support))
    (hf : ∀ n, frequencies (g n) = T.dilate n)
    (h : ∀ n, Weak (g n) e c (v n) (b n)) :
    Set.Subsingleton {t | Represented g e c b t} := by
  intro t ht s hs
  by_contra hne
  apply different T hc hd hv hne
  have e0 := (Represented.difference ht hs).summable hi
  refine e0.congr fun n => ?_
  rw [(h n).between hc s t,hf n]

#print axioms single
#print axioms different
#print axioms Represented.difference
#print axioms at_most_one

end ADM.Quantum.HJ.TensorCubic
