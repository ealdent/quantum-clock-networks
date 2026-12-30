import ModularTime.HeatCapacity
import ModularTime.Phases

/-! A finite set of integer frequencies can be fully dephased on
a single period with a finite prior, independently of the populations. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}

def level (k : ℤ) : ℝ := 2*π*(k:ℝ)
def node (i : Fin n) : Interval :=
  ⟨(i.val:ℝ)/n,by positivity,(div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (by positivity))⟩
def weight (_ : Fin n) := (1:ℝ)/n

theorem node_pos (i : Fin n) : 0 < weight i := by
  have hn := Nat.zero_lt_of_lt i.isLt
  unfold weight; positivity

theorem unit (hn : 0 < n) : ∑ i : Fin n, weight i = 1 := by
  simp [weight,hn.ne']

theorem full (k : ℤ) : wave (level k) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-k,?_⟩
  unfold level
  push_cast
  ring

theorem unique (x : ℝ) (p : 0 < |x|) (h : |x| < 2*π) :
    wave x ≠ 1 := by
  intro eq
  obtain ⟨k,e⟩ := Complex.exp_eq_one_iff.mp eq
  have m := congrArg Complex.im e
  simp [Complex.mul_im,Complex.mul_re] at m
  have v : x = -(k:ℝ)*(2*π) := by linarith
  rw [v,abs_mul,abs_neg,abs_of_pos (show 0 < 2*π by positivity)] at h
  have z : |k| < (1:ℤ) := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by simpa using h :
      |(k:ℝ)| * (2*π) < 1*(2*π)) (by positivity : 0 ≤ 2*π))
  have y := abs_lt.mp z
  have : k = 0 := by omega
  simp [this] at v
  simp [v] at p

theorem vanish {k : ℤ} (ne : k ≠ 0) (h : |(k:ℝ)| < n) :
    ∑ i : Fin n, wave (level k * (node i).val) = 0 := by
  have hp : 0 < (n:ℝ) := (abs_nonneg _).trans_lt h
  have a : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast ne)
  let z := wave (level k / n)
  have p (m : ℕ) : z^m = wave (level k * ((m:ℝ)/n)) := by
    unfold z wave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have u : z^n = 1 := by rw [p,div_self hp.ne',mul_one,full]
  have v : z ≠ 1 := by
    apply unique
    · rw [level,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (show 0 < 2*π by positivity)]
      positivity
    rw [level,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (show 0 < 2*π by positivity)]
    exact (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left h (by positivity))
  have g := (vanish_iff (n := n) (z := z) (w := 1) (by exact_mod_cast hp) norm_one).mpr
    ⟨by rw [one_pow];exact u,v⟩
  simpa only [beat,map_one,mul_one,p,node] using g

theorem marginal (C : Clock d) (k : Fin d → ℤ) (inj : Function.Injective k)
    (h : C.energy = level ∘ k) :
    ∃ μ : Measure Interval, IsProbabilityMeasure μ ∧ C.source.average μ = D C.p := by
  let a (i j : Fin d) := |((k i - k j:ℤ):ℝ)|
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ i, ∑ j, a i j)
  have pos (i j) : 0 ≤ a i j := abs_nonneg _
  have p : 0 < n := by
    exact_mod_cast (sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos i j))).trans_lt hn
  have b (i j) : a i j < n := by
    have s (l) : 0 ≤ ∑ j, a l j := sum_nonneg fun m _ => pos l m
    exact (single_le_sum (fun l _ => pos i l) (mem_univ j)).trans_lt
      ((single_le_sum (fun l _ => s l) (mem_univ i)).trans_lt hn)
  let m := tickets (node (n := n)) weight
  haveI mp : IsProbabilityMeasure m := probability node node_pos (unit p)
  refine ⟨m,mp,?_⟩
  ext i j
  by_cases eq : i = j
  · subst j
    rw [C.average_cell,D,diagonal_apply_eq,sub_self]
    have t : (√(C.p i):ℂ)^2 = C.p i := by exact_mod_cast Real.sq_sqrt (C.pos i)
    simp [← sq,t,wave]
  rw [C.average_cell,D,diagonal_apply_ne _ eq,h,Function.comp_apply,Function.comp_apply,
    show level (k i)-level (k j) = level (k i-k j) by simp [level,mul_sub]]
  have v := vanish (sub_ne_zero.mpr (inj.ne eq)) (b i j)
  unfold m
  rw [integral_tickets node node_pos]
  simp only [weight,← Finset.smul_sum,v,smul_zero,mul_zero]

end
end ModularTime.Lattice
