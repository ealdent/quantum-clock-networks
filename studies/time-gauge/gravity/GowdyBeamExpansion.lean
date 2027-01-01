import GowdyBeamAction

/-! # The complete infinite vacuum tail and the two active oscillators -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Finset

theorem displaced {w : Modes} {N i : ℕ} (hn : ∀ j ≥ N, w.val j = origin)
    (hi : i < N) (x : H₂) :
    displacement w N (slot (pack rest) i x) = slot (pack w) i (W₂ (w.val i) x) := by
  rw [displacement,slot_apply,slot_apply,pack_rest,cutoff_ket]
  apply congrArg ket
  apply Subtype.ext
  funext j
  rw [change_apply]
  by_cases h : j = i
  · subst j
    simp [fill,hi]
  by_cases hj : j < N
  · simp only [mem_range,if_pos hj,fill,if_neg h]
    exact W₂_vacuum _
  simp only [mem_range,if_neg hj,fill,if_neg h]
  exact (vacant w j (hn j (le_of_not_gt hj))).symm

def extra (B : Prescription) (w : Modes) (i : ℕ) :=
  slot (pack w) i (W₂ (w.val i) (fluctuation (B.F i) (w.val i)))

theorem expand_site (B : Prescription) {w : Modes} {N i : ℕ}
    (hn : ∀ j ≥ N, w.val j = origin) (hi : i < N) :
    B.term w i - displacement w N (B.term rest i) =
      (classical (B.F i) (w.val i):ℂ) • gen w + extra B w i := by
  simp only [Prescription.term,localAct,displaced hn hi]
  rw [show rest.val i = origin by rfl]
  rw [←map_sub,site_action,map_add,map_smul]
  have h : slot (pack w) i (coherent (w.val i)) = gen w := slot_self (pack w) i
  rw [h]
  rfl

theorem extra_norm (B : Prescription) (w : Modes) (i : ℕ) :
    ‖extra B w i‖ = ‖fluctuation (B.F i) (w.val i)‖ := by
  rw [extra,slot_norm,LinearIsometryEquiv.norm_map]

theorem empty_site (B : Prescription) {w : Modes} {i : ℕ} (hi : w.val i = origin) :
    (classical (B.F i) (w.val i):ℂ) • gen w + extra B w i = 0 := by
  simp [extra,hi,fluctuation,classical,linear,origin,fstZ,sndZ,label,Form.eval]

def signalPart (B : Prescription) (n : ℕ) (r : ℝ) :=
  classical (B.F 0) ((data n r).val 0) + classical (B.F (n+1)) ((data n r).val (n+1))

def remainder (B : Prescription) (n : ℕ) (r : ℝ) :=
  displacement (data n r) (n+2) (B.act rest) +
    extra B (data n r) 0 + extra B (data n r) (n+1)

theorem expansion (B : Prescription) (n : ℕ) (r : ℝ) :
    B.act (data n r) = (signalPart B n r:ℂ) • input n r + remainder B n r := by
  have hn : ∀ j ≥ n+2, (data n r).val j = origin := by
    intro j hj
    simp [data,modePair,show j ≠ 0 by omega,show j ≠ n+1 by omega]
  rw [displace_action B (data n r) (n+2) hn]
  have ho : ∀ i ∈ range n, B.term (data n r) (i+1) -
      displacement (data n r) (n+2) (B.term rest (i+1)) = 0 := by
    intro i hi
    have h := mem_range.mp hi
    rw [expand_site B hn (show i+1 < n+2 by omega)]
    exact empty_site B (by simp [data,modePair,show i ≠ n by omega])
  rw [sum_range_succ,sum_range_succ',sum_eq_zero ho,zero_add,
    expand_site B hn (by omega : 0 < n+2),expand_site B hn (show n+1 < n+2 by omega),
    signalPart,Complex.ofReal_add,add_smul,input,remainder]
  abel

#print axioms expand_site
#print axioms expansion

end ADM.Gowdy.Beam
