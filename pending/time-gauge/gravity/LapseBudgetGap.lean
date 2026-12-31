import LapseBudgetDecay

/-! # A regular smeared state must leave the domain even after graph closure -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}
variable {S : Type} [CommRing S] {w : Waves 3 S} {t : Study S E}
variable {g : Mode → ℝ} {out : S → S → E}

def packet (t : Study S E) (w : Waves 3 S) (j : Test) (k : Mode) :=
  decay k • t.F (labelAt w j k) t.ψ.val

theorem bounded_packet (hm : (t.table w).Mass 0) (j : Test) :
    ∃ B : ℝ, ∀ k, ‖packet t w j k‖ ≤ B := by
  refine ⟨Real.sqrt (∑' k, power ((t.table w).mark k)),?_⟩
  intro k
  rw [packet,norm_smul,Real.norm_eq_abs,abs_of_pos (decay_pos k)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (decay_le k)).trans
    (Real.le_sqrt_of_sq_le ?_)
  have hp : Study.Mode w k (labelAt w j k) := by unfold labelAt; split <;> simp [Study.Mode]
  exact (marked hp).trans ((mass_zero_iff.mp hm).le_tsum k (fun _ _ => power_nonneg _))

/-- Fix the lapse and the real trigonometric quadrature first.
    No closed linear extension containing the individual mode tests
    can contain every one of their absolutely weighted superpositions. -/
def Gap (t : Study S E) (w : Waves 3 S) (out : S → S → E) : Prop :=
  ∃ j : Test, ∀ D : ClosedAction E,
    (∀ k, (t.F (labelAt w j k) t.ψ.val, out (advance w j) (labelAt w j k)) ∈ D.graph) →
    ∃ a : Coeff, Summable (fun k => ‖a k • packet t w j k‖) ∧
      ∀ y, ((∑' k, a k • packet t w j k),y) ∉ D.graph

theorem domain_gap [CompleteSpace E] (h : Singular w out) (hm : (t.table w).Mass 0) :
    Gap t w out := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨C,hu⟩ := bounded_packet hm j
  refine ⟨j,fun D hd => ?_⟩
  by_contra hg
  push Not at hg
  obtain ⟨B,_,he⟩ := domain_limit (D:=D)
    (V:=fun k => decay k • out (advance w j) (labelAt w j k)) hu
    (fun k => D.graph.smul_mem (decay k) (hd k))
    (fun a => hg a (synth_sum hu a))
  exact hj (B^2) (excess_bound he)
#print axioms bounded_packet
#print axioms domain_gap

end ADM.LapseShell.Budget
