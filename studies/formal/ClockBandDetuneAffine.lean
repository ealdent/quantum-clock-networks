import Formal.ClockPhaseDriftOpen

/-!
Preserve both endpoints of a ladder by an affine change
of origin and units. The occupation information in a sum
of a fixed number of energies is preserved exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


omit [Fintype Z] in
theorem scale (p : Resolves F ρ) {c : ℝ} (h : c ≠ 0) :
    Resolves (fun i => F i * c) ρ := by
  intro I _ x y a b e
  simp only [PhaseDrift.frequency,← sum_mul,mul_left_inj' h] at e
  exact p a b e

def normalized (G : Fin d → ℝ) (o l : Fin d) (i : Fin d) :=
  (G i - G o) * (l.val / (G l - G o))

theorem resolves {o l : Fin d} (g : LinearIndependent ℚ G) (p : 0 < l.val)
    (h : G o < G l) (r : ℕ) :
    Resolves (ExchangeRead.localFreq (normalized G o l)) (band d r) := by
  have b : Resolves (ExchangeRead.localFreq G) (band d r) := by
    refine PhaseDrift.lift g Prod.fst (fun i => (i,i)) ?_
    rintro ⟨i,j⟩ y e
    exact Prod.ext rfl (present e).1
  have t : 0 < (l.val:ℝ) / (G l - G o) := div_pos (by exact_mod_cast p) (sub_pos.mpr h)
  have z : Resolves (fun x : Site d => ExchangeRead.localFreq G x + -G o) (band d r) :=
    PhaseDrift.shifted b (-G o)
  have a : Resolves (fun x : Site d => (ExchangeRead.localFreq G x + -G o) *
      (l.val / (G l - G o))) (band d r) := BandDetune.scale z t.ne'
  intro I _ x y h k e
  exact a h k e

theorem endpoints {o l : Fin d} (h : G o < G l) :
    normalized G o l o = 0 ∧ normalized G o l l = l.val := by
  simp only [normalized,sub_self,zero_mul,true_and]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem ordered {o l : Fin d} (p : 0 < l.val)
    (u : StrictMono G) (h : o < l) : StrictMono (normalized G o l) := by
  intro i j e
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (u e) _)
    (div_pos (by exact_mod_cast p) (sub_pos.mpr (u h)))

end ClockNetwork.BandDetune
