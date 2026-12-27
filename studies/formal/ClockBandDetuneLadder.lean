import Formal.ClockBandDetuneBounds

/-!
Choose complementary local spectra jointly. Keep the
width, zero of energy, ordering of levels and populated
total energy fixed. Resolve occupation counts on every
matched Fourier band at once.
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


structure Ladder (A B : Fin d → ℝ) (δ : ℝ) : Prop where
  first : StrictMono A
  second : StrictAnti B
  paired : ∀ i, A i + B i = (d:ℝ)-1
  range : ∀ i, 0 ≤ A i ∧ 0 ≤ B i
  bottom : ∀ i, i.val = 0 → A i = 0
  top : ∀ i, i.val+1 = d → B i = 0
  near : ∀ i, |A i - FlatClock.first d i| < δ ∧ |B i - FlatClock.second d i| < δ

theorem complement (a : StrictMono A) {o l : Fin d} (p : o.val = 0) (q : l.val+1 = d)
    (u : A o = 0) (v : A l = l.val) (b : ∀ i, |A i - i.val| < δ) :
    Ladder A (fun i => (d:ℝ)-1-A i) δ := by
  have e (i : Fin d) : o ≤ i ∧ i ≤ l := by
    change o.val ≤ i.val ∧ i.val ≤ l.val
    omega
  have c : (l.val:ℝ) + 1 = d := by exact_mod_cast q
  refine ⟨a,fun i j h => sub_lt_sub_left (a h) _,fun _ => by ring,?_,?_,?_,?_⟩
  · intro i
    have s := a.monotone (e i).1
    have t := a.monotone (e i).2
    constructor <;> linarith
  · intro i h
    exact (congrArg A (Fin.ext (h.trans p.symm))).trans u
  · intro i h
    have f : i = l := Fin.ext (by omega)
    rw [f,v];linarith
  intro i
  refine ⟨b i,?_⟩
  rw [FlatClock.second,sub_sub_sub_cancel_left,abs_sub_comm]
  exact b i

theorem ladders (p : 2 ≤ d) (w : 0 < δ) :
    ∃ A B : Fin d → ℝ, Ladder A B δ ∧
      ∀ r, Resolves (ExchangeRead.localFreq A) (band d r) := by
  let o : Fin d := ⟨0,by omega⟩
  let l : Fin d := ⟨d-1,by omega⟩
  have a : 0 < l.val := by dsimp [l];omega
  have q : l.val+1 = d := by dsimp [l];omega
  have y : o < l := a
  let β := min 1 (δ/2)
  have b : 0 < β := lt_min one_pos (half_pos w)
  obtain ⟨G,g,u⟩ := PhaseDrift.detune (FlatClock.first d) b
  have h := increasing u (min_le_left ..)
  have f := ordered a h y
  have z := endpoints (h y)
  refine ⟨_,_,complement f (o:=o) (l:=l) rfl q z.1 z.2 ?_,fun r => resolves g a (h y) r⟩
  intro i
  have t : i ∈ Set.Icc o l := by
    change 0 ≤ i.val ∧ i.val ≤ d-1
    omega
  exact (restored rfl u h y t).trans_le (by linarith only [show β ≤ δ/2 from min_le_right ..])

end ClockNetwork.BandDetune
