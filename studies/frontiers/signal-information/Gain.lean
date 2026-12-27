import Frontiers.signal_information.extensions.Strict

/-! Complete D1 test for pure ensembles with a nonnegative
Gram matrix. The entropy gain is strict. A competing ensemble may
use arbitrary complex phases and any finite dimension. -/
namespace SignalLab
open SignalInfo Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {n d : ℕ} {p : Fin n → ℝ} {x : Vectors n d} {G : RMat (Fin n)}

/-- Pairwise magnitude, unchanged by rephasing. -/
def closeness (x : Vectors n d) (i j : Fin n) := ‖overlap x i j‖

theorem symmetric (x : Vectors n d) (i j : Fin n) :
    closeness x i j = closeness x j i := by
  have e : star (overlap x j i) = overlap x i j := by
    simp only [overlap,star_sum,StarMul.star_mul,star_star]
  rw [closeness,closeness,← e,norm_star]

def Gain (hp : ∀ i, 0 < p i) (x : Vectors n d) :=
  ∃ (m : ℕ) (y : Vectors n m), Units y ∧
    (∀ i j, i ≠ j → closeness x i j ≤ closeness y i j) ∧ info hp x < info hp y

def StrictGain (hp : ∀ i, 0 < p i) (x : Vectors n d) :=
  ∃ y : Vectors n n, Units y ∧
    (∀ i j, i ≠ j → closeness x i j < closeness y i j) ∧ info hp x < info hp y

theorem StrictGain.weak {hp : ∀ i, 0 < p i} (h : StrictGain hp x) : Gain hp x := by
  obtain ⟨y,u,b,s⟩ := h
  exact ⟨_,y,u,fun i j ne => (b i j ne).le,s⟩

theorem same_info (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (s : G.PosSemidef) (unit : Units x) (g : gram p x = toComplex G) :
    (∀ i, G i i = p i) ∧ info hp x = seriesEntropy G := by
  have a (i : Fin n) : G i i = p i := by
    have e := diag hp x unit i
    rwa [g,toComplex,Matrix.map_apply,Complex.ofReal_inj] at e
  have t : G.trace = 1 := by simp only [Matrix.trace,diag_apply,a,sp]
  exact ⟨a,(gram_info hp x).trans ((congr_entropy g _ _).trans
    (seriesEntropy_eq_vNEntropy s t).symm)⟩

/-- Negative off-diagonal signs exclude D2 for arbitrary alphabet
size, even when the competing signals are linearly dependent. -/
theorem no_drop (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (s : G.PosSemidef) (unit : Units x) (g : gram p x = toComplex G)
    (neg : ∀ i j, i ≠ j → G i j ≤ 0)
    {m : ℕ} (y : Vectors n m) (v : Units y)
    (smaller : ∀ i j, i ≠ j → closeness y i j ≤ closeness x i j) :
    info hp x ≤ info hp y := by
  obtain ⟨a,b⟩ := same_info hp sp s unit g
  have t : G.trace = 1 := by simp only [Matrix.trace,diag_apply,a,sp]
  have w : (gram p y).trace = 1 := by simp [Matrix.trace,diag hp y v,← Complex.ofReal_sum,sp]
  rw [b,seriesEntropy_eq_vNEntropy s t,gram_info hp y]
  apply negative_offdiag_min_entropy s t (gram_pos p y) w
  · exact fun i => by rw [diag hp y v,a]
  intro i j ne
  have r := mul_le_mul_of_nonneg_left (smaller i j ne) (Real.sqrt_nonneg (p i*p j))
  rwa [closeness,closeness,← gram_norm hp,← gram_norm hp,g,toComplex,Matrix.map_apply,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (neg i j ne)] at r

variable [NeZero n]

/-- Dimension n and strict improvements of every pair suffice
whenever any finite-dimensional weak improvement raises entropy. -/
theorem strict_iff (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (lt : ∀ i j, i ≠ j → closeness x i j < 1) :
    StrictGain hp x ↔ Gain hp x := by
  refine ⟨StrictGain.weak,?_⟩
  rintro ⟨m,y,u,r,s⟩
  obtain ⟨H,h,K,k,off,eq,_⟩ := certificate hp sp (symmetric x) lt
  have z := s.trans_le ((pure_bound k off hp sp y u r).trans_eq eq)
  exact strict_replacement hp sp lt h z

/-- The exact obstruction to raising the entropy for a
phase-aligned ensemble. In particular a singular aligned Gram with
no identical rays always admits a strict gain. -/
theorem no_gain_iff (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (s : G.PosSemidef) (unit : Units x) (g : gram p x = toComplex G)
    (pos : ∀ i j, i ≠ j → 0 ≤ G i j)
    (lt : ∀ i j, i ≠ j → closeness x i j < 1) :
    ¬ Gain hp x ↔ (∀ i, 0 < s.isHermitian.eigenvalues i) ∧
      (∀ i j, i ≠ j → 0 ≤ matLog s.isHermitian i j) := by
  obtain ⟨a,b⟩ := same_info hp sp s unit g
  have on (i j : Fin n) (ne : i ≠ j) : Real.sqrt (p i*p j) * closeness x i j = G i j := by
    rw [closeness,← gram_norm hp,g,toComplex,Matrix.map_apply,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (pos i j ne)]
  have h : G ∈ Feasible p (closeness x) := ⟨s,a,fun i j ne => (on i j ne).le⟩
  constructor
  · intro impossible
    have bound (H : RMat (Fin n)) (hH : H ∈ Feasible p (closeness x)) :
        seriesEntropy H ≤ seriesEntropy G := by
      obtain ⟨y,u,_,e,t⟩ := realize_bound hp sp hH
      exact le_of_not_gt fun better => impossible ⟨_,y,u,t,by rw [e,b];exact better⟩
    obtain ⟨p',k,_⟩ := maximizer_kkt hp sp (symmetric x) lt h bound
    exact ⟨p',k⟩
  · rintro ⟨p',k⟩ ⟨m,y,u,t,gain⟩
    have e := exact_price h sp p' (by intro i j ne; rw [on i j ne,sub_self,mul_zero])
    exact (not_le_of_gt gain) (((pure_bound (matLog_isHermitian _) k hp sp y u t).trans_eq e).trans_eq b.symm)

theorem strict_gain_iff (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (s : G.PosSemidef) (unit : Units x) (g : gram p x = toComplex G)
    (pos : ∀ i j, i ≠ j → 0 ≤ G i j)
    (lt : ∀ i j, i ≠ j → closeness x i j < 1) :
    StrictGain hp x ↔ (∃ i, s.isHermitian.eigenvalues i = 0) ∨
      ∃ i j, i ≠ j ∧ matLog s.isHermitian i j < 0 := by
  rw [strict_iff hp sp lt,← not_iff_not, no_gain_iff hp sp s unit g pos lt]
  push_neg
  have e (i : Fin n) : 0 < s.isHermitian.eigenvalues i ↔ s.isHermitian.eigenvalues i ≠ 0 :=
    (s.eigenvalues_nonneg i).lt_iff_ne.trans ne_comm
  simp [e]

end
end SignalLab
