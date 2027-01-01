import LieCompressCompatible

/-! # Exact compressions of Lie words by traceless Hermitian generators -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Filter

def through (ι : Type) (d : ℕ) : Set (Bracket ι) := {q | q.degree ≤ d}

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

theorem high_trace (E : Type) [Fintype E] [DecidableEq E] (d : ℕ) (r : ℝ) (i : ι) :
    (high E d r i).trace = 0 := by
  rw [high,amp,trace_kronecker,scaled_trace,zero_mul]

theorem hidden_lie (d : ℕ) {F : List ι → Mat E} (hF : RealData F) :
    ∀ᶠ r : ℝ in atTop, ∃ V : Matrix (Hidden ι E d) E ℂ,
      Vᴴ * V = 1 ∧ ∀ q : Bracket ι, q.degree ≤ d →
        compress V (q.eval (high E d r)) = q.expand F := by
  filter_upwards [hidden_moments d hF] with r hr
  obtain ⟨V,hV,h⟩ := hr
  refine ⟨V,hV,?_⟩
  intro q hq
  rw [← q.compression]
  have he := q.expand_eq (F:=fun w => compress V (word (high E d r) w))
    (G:=fun w => average E (word (scaled d r) w) + F w)
    (fun w hw => h w (hw.le.trans hq))
  rw [he,q.expand_add,q.scalar_trace E (scaled d r) (scaled_trace d r),zero_add]

/-- A necessary and sufficient condition stated solely in terms of formal
word identities. A single family realizes every bracket through degree d. -/
theorem characterization (d : ℕ) (T : Bracket ι → Mat E) :
    Compatible (through ι d) T ↔
      ∀ᶠ r : ℝ in atTop, ∃ V : Matrix (Hidden ι E d) E ℂ,
        Vᴴ * V = 1 ∧ (∀ i : ι, (high E d r i).IsHermitian ∧ (high E d r i).trace = 0) ∧
        ∀ q : Bracket ι, q.degree ≤ d → compress V (q.eval (high E d r)) = T q := by
  constructor
  · intro h
    obtain ⟨F,hF,hT⟩ := h.extend
    filter_upwards [hidden_lie d hF] with r hr
    obtain ⟨V,hV,h⟩ := hr
    exact ⟨V,hV,fun i => ⟨high_hermitian _ _ _ i,high_trace _ _ _ i⟩,
      fun q hq => (h q hq).trans (hT q hq)⟩
  intro h
  obtain ⟨r,V,_,hg,hm⟩ := h.exists
  exact compatible_compression (fun i => (hg i).1) V hm

omit [Fintype ι] [DecidableEq ι] in
/-- Compensate for an arbitrary low block B and high weight s. This table
only prescribes nonempty products. -/
theorem RealData.correct {F : List ι → Mat E} (hF : RealData F)
    {B : ι → Mat E} (hB : ∀ i, (B i).IsHermitian) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ∃ G : List ι → Mat E, RealData G ∧
      ∀ q : Bracket ι, c • q.eval B + s • q.expand G = q.expand F := by
  classical
  let G := fun w : List ι => if w = [] then 0 else s⁻¹ • (F w - c • word B w)
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · simp [G]
  · intro w
    by_cases hw : w = []
    · simp [G,hw]
    simp only [G,List.reverse_eq_nil_iff,hw,if_false,hF.reverse,word_reverse hB,
      conjTranspose_smul,star_trivial,conjTranspose_sub]
  intro q
  have he : q.expand G = q.expand (fun w => s⁻¹ • (F w + (-c) • word B w)) := by
    apply q.expand_eq
    intro w hw
    have hn : w ≠ [] := fun e => q.positive.ne (by rw [← hw,e];rfl)
    simp [G,hn,sub_eq_add_neg]
  rw [he,q.expand_map (fun a : Mat E => s⁻¹ • a) (smul_sub _) (fun w => F w + (-c) • word B w),
    q.expand_add,q.expand_map (fun a : Mat E => (-c) • a) (smul_sub _) (word B),
    q.expand_word,smul_smul,mul_inv_cancel₀ hs,one_smul,neg_smul]
  abel

#print axioms through
#print axioms high_trace
#print axioms hidden_lie
#print axioms characterization
#print axioms RealData.correct
end ADM.Quantum.LieCompress
