import Formal.ClockInterveneOutside

/-! A sharp cost for a hidden correlation regardless of the size
and spectrum of the accessible links. Includes a strong common input
for the two errors and a fixed local conserving measurement. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {M X Y : Type}
open scoped Classical

def localReport (M : Type) : Report (Register M) :=
  fun r s => leaveAlone (detector r s)

theorem local_valid [Fintype M] : Complete (localReport M) := by
  refine ⟨fun _ _ => on_links (detector_pos _ _),?_⟩
  funext i j
  have h := congrFun (congrFun complete_detector (erase i)) (erase j)
  simp only [agreement,Pi.add_apply] at h
  simp only [aligned,localReport,leaveAlone,Pi.add_apply,← add_mul,h]
  simp [diagOne,erase,Prod.ext_iff]
  split_ifs <;> simp_all

theorem local_invariant (K : M → ℝ) (r s : Bool) :
    Invariant (outside K) (localReport M r s) :=
  conserving K (detector_fixed r s)

variable [Fintype X] [Fintype Y]

theorem unchanged_error (E : X → ℝ) (G : Y → ℝ) (m : X × Y) (ρ : Table Box) :
    errors E G (store m ρ) (localReport (X × Y)) = radius target ρ := by
  funext a b
  simp only [errors,obsError,localReport,store_answer,radius,count]

def Feasible (E : X → ℝ) (G : Y → ℝ) (c d u : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (L : Z → ℝ)
      (ρ : Table ((Pair × X × Y) × Z)) (D : Report ((Pair × X × Y) × Z)),
    State ρ ∧ Invariant (sumLaw (sumLaw energy (sumLaw E G)) L) ρ ∧
    Close ρ (separate ρ) c ∧ Complete D ∧
    (∀ a b, errors E G ρ D a b ≤ d) ∧ mean (errors E G ρ D) ≤ u

theorem local_witness (E : X → ℝ) (G : Y → ℝ) (m : X × Y)
    {c d u : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (a : 1/4 ≤ c+d) (b : 1/4 ≤ c+2*u) :
    let D := localReport (X × Y)
    ∃ ρ : Table (Register (X × Y)),
      State ρ ∧ Invariant (outside (sumLaw E G)) ρ ∧ Close ρ (separate ρ) c ∧
      Complete D ∧ (∀ r s, Invariant (outside (sumLaw E G)) (D r s)) ∧
      (∀ i j, errors E G ρ D i j ≤ d) ∧ mean (errors E G ρ D) ≤ u := by
  intro D
  let t := min 1 (4*c)
  have h₀ : 0 ≤ t := le_min (by norm_num) (by positivity)
  have h₁ : t ≤ 1 := min_le_left _ _
  have h₂ : t ≤ 4*c := min_le_right _ _
  have hd' : 1-4*d ≤ t := le_min (by linarith) (by linarith)
  have hu' : 1-8*u ≤ t := le_min (by linarith) (by linarith)
  obtain ⟨s,j,l⟩ := linked_valid h₀ h₁
  refine ⟨store m (linked t),stored_state m s,store_fixed _ _ j,
    fun F f => (store_close m l F f).trans (by linarith),local_valid,
    local_invariant _,?_⟩
  dsimp only [D]
  rw [unchanged_error]
  constructor
  · intro i j
    rw [linked_error h₁]
    split <;> linarith
  norm_num [mean,Fintype.sum_bool,linked_error h₁]
  linarith

/-- Allow varying finite bypasses and unrestricted joint measurement
in the lower bound. The upper bound needs only the original four
qubits and the two ordinary separate comparisons, with any links. -/
theorem sharp [Nonempty X] [Nonempty Y] (E : X → ℝ) (G : Y → ℝ)
    {c d u : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    Feasible E G c d u ↔ 1/4 ≤ c+d ∧ 1/4 ≤ c+2*u := by
  constructor
  · rintro ⟨Z,_,L,ρ,D,s,h,k,v,f,g⟩
    have t := necessary (E := E) (G := G) s (left_fixed h) k v
    exact ⟨t.1 d f, t.2.trans (by linarith)⟩
  rintro ⟨a,b⟩
  obtain ⟨m⟩ := (inferInstance : Nonempty (X × Y))
  obtain ⟨ρ,s,h,k,v,_,f,g⟩ := local_witness E G m hc hd hu a b
  exact ⟨Pair,inferInstance,energy,ρ,localReport _,s,h,k,v,f,g⟩
end Pulse

end ClockNetwork.Intervene.Carrier
