import GowdyStatLower
import GowdyStatRobust
import GowdyStatConsistent

/-! # Identifiability and the known preparation assumption

Separation of the variance sequence is equivalent both to arbitrarily
accurate finite protocols on compact ranges and to a single almost-sure
reading from an infinite sequence of independent preparations. Allowing
the launch time itself to be unknown destroys this global conclusion.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


variable {s t r u δ : ℝ}

theorem bothY_eq (he : ∀ n,
    (scaled (freq n) s t).position = (scaled (freq n) r u).position) :
    bothY s t = bothY r u := by
  have hσ : sigmaY s t = sigmaY r u := by
    funext n
    rw [sigmaY,sigmaY,spread,spread,he n]
  rw [bothY,bothY,yLaw,yLaw,hσ]

theorem iid_eq (he : bothY s t = bothY r u) : iid s t = iid r u := by
  unfold iid
  congr 1
  funext n
  exact he

theorem same_law_bound {N : ℕ} (he : bothY s t = bothY r u) (read : Data N → ℝ)
    (hsep : 2*δ ≤ |log t-log u|) :
    1 ≤ (draws s t N).real {ω | δ ≤ |log t-read ω|} +
      (draws r u N).real {ω | δ ≤ |log u-read ω|} := by
  letI := bothY_probability r u
  have hb : overlap s t r u = 1 := by
    rw [overlap,he,inf_idem,measureReal_univ_eq_one]
  simpa only [hb,one_pow] using finite_lower s t r u read hsep

def FiniteReading (s : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∀ δ ρ : ℝ, 0 < δ → 0 < ρ →
    ∃ (T : Test) (N : ℕ) (D : T.Counts N → ℚ), 0 < N ∧
      ∀ t ∈ K, (draws s t N).real (T.failure D t δ) ≤ ρ

theorem finite_iff (hs : 0 < s) : FiniteReading s ↔ Separates s := by
  constructor
  · intro h t u ht hu he
    by_contra hn
    have hne : log t ≠ log u := fun eq => hn (by
      rw [← exp_log ht,← exp_log hu,eq])
    let δ := |log t-log u|/2
    have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hk : ({t,u} : Set ℝ) ⊆ Ioi 0 := by
      rintro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact ht
      · exact hu
    obtain ⟨T,N,D,_,hD⟩ := h _ (isCompact_singleton.insert _) hk δ (1/4) hδ (by norm_num)
    have hp := same_law_bound (bothY_eq he) (T.answer D)
      (show 2*δ ≤ |log t-log u| by unfold δ; linarith)
    have ha : (draws s t N).real (T.failure D t δ) +
        (draws s u N).real (T.failure D u δ) ≤ 1/4+1/4 :=
      add_le_add (hD t (by simp)) (hD u (by simp))
    exact (by norm_num : ¬ (1:ℝ) ≤ 1/4+1/4) (hp.trans ha)
  · intro hinj K hK hk δ ρ hd hr
    obtain ⟨T,hT⟩ := uniform_reading hs hinj hK hk hd
    obtain ⟨N,hN,h⟩ := hT ρ hr
    obtain ⟨D,hD⟩ := h N le_rfl
    exact ⟨T,N,D,hN,hD⟩

def StreamReading (s : ℝ) : Prop :=
  ∃ read : Stream → ℝ, Measurable read ∧
    (∀ (θ : ℕ → Tower) (ω : Stream), read (fun i => turn (θ i) (ω i)) = read ω) ∧
    ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂iid s t, read ω = t

theorem stream_iff (hs : 0 < s) : StreamReading s ↔ Separates s := by
  refine ⟨?_,recovered_stream hs⟩
  rintro ⟨read,_,_,h⟩ t u ht hu he
  have ha := h t ht
  rw [iid_eq (bothY_eq he)] at ha
  obtain ⟨_,ht',hu'⟩ := (ha.and (h u hu)).exists
  exact ht'.symm.trans hu'

theorem at_launch (hs : 0 < s) (hr : 0 < r) : bothY s s = bothY r r := by
  apply bothY_eq
  intro n
  simp only [Step.position,scaled,(launch_data (freq_pos n) hs 1 0).1,
    (launch_data (freq_pos n) hs 0 1).1,(launch_data (freq_pos n) hr 1 0).1,
    (launch_data (freq_pos n) hr 0 1).1]

/-- Even countably many copies cannot recover an arbitrary positive time
without calibration if the observation may be at launch. -/
theorem unknown_launch (hs : 0 < s) (hr : 0 < r) (read : Stream → ℝ)
    (ha : ∀ᵐ ω ∂iid s s, read ω = s) (hb : ∀ᵐ ω ∂iid r r, read ω = r) :
    s = r := by
  rw [iid_eq (at_launch hs hr)] at ha
  obtain ⟨_,a,b⟩ := (ha.and hb).exists
  exact a.symm.trans b

#print axioms bothY_eq
#print axioms iid_eq
#print axioms same_law_bound
#print axioms finite_iff
#print axioms stream_iff
#print axioms at_launch
#print axioms unknown_launch
end ADM.Gowdy.UV.Stat
