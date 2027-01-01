import TorusFormFinite

/-! # Diagonal counterterms cancel between preparations with opposite vacuum phase -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {α : Type} [Fintype α]

def form (H : α → α → ℂ) (x y : α → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (x i) * H i j * y j

def expectation (H : α → α → ℂ) (x : α → ℂ) : ℝ := (form H x x).re

theorem form_hermitian (H : α → α → ℂ) (hh : ∀ i j, H i j = conj (H j i))
    (x y : α → ℂ) : form H x y = conj (form H y x) := by
  simp only [form,map_sum,map_mul,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hh j i]
  ring

theorem form_difference (H : α → α → ℂ) (x y : α → ℂ) :
    form H (x+y) (x+y) - form H (x-y) (x-y) =
      2 * (form H x y + form H y x) := by
  simp only [form,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  ring

theorem expectation_scale (H : α → α → ℂ) (x : α → ℂ) (a : ℝ) :
    expectation H (fun i => (a:ℂ) * x i) = a^2 * expectation H x := by
  have he : form H (fun i => (a:ℂ) * x i) (fun i => (a:ℂ) * x i) =
      (↑(a^2) : ℂ) * form H x x := by
    simp only [form,Finset.mul_sum,Complex.ofReal_pow,map_mul,Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [expectation,he,Complex.re_ofReal_mul,expectation]

variable [DecidableEq α]

def delta (q : α) (i : α) : ℂ := if i = q then 1 else 0

theorem form_delta (H : α → α → ℂ) (q : α) (x : α → ℂ) :
    form H x (delta q) = read (fun i => H i q) x := by
  simp [form,read,delta]

theorem expectation_difference (H : α → α → ℂ) (hh : ∀ i j, H i j = conj (H j i))
    (q : α) (x : α → ℂ) :
    expectation H (x + delta q) - expectation H (x - delta q) =
      4 * (read (fun i => H i q) x).re := by
  rw [expectation,expectation,← Complex.sub_re,form_difference,form_hermitian H hh (delta q) x,
    form_delta]
  simp
  ring

def intensity (x : α → ℂ) : α → ℝ := fun i => ‖x i‖^2

omit [Fintype α] in
theorem intensity_plus_minus {q : α} {x : α → ℂ} (hx : x q = 0) (i : α) :
    ‖(x + delta q) i‖^2 = ‖(x - delta q) i‖^2 := by
  by_cases hi : i = q
  · simp [hi,hx]
  · simp [delta,hi]

theorem sq_add_delta {q : α} {x : α → ℂ} {W : α → ℝ} (hx : x q = 0) (hw : W q = 1) :
    sq W (x + delta q) = sq W x + 1 := by
  have he (i : α) : W i * ‖(x + delta q) i‖^2 =
      W i * ‖x i‖^2 + (if i = q then 1 else 0) := by
    by_cases hi : i = q
    · simp [hi,hx,hw,delta]
    · simp [hi,delta]
  simp only [sq,he,Finset.sum_add_distrib]
  simp

/-- Equal intensities and opposite vacuum phases give a large contrast between
two unit cost preparations. No estimate of the excited-excited block is used. -/
theorem opposite_phases (H : α → α → ℂ) (hh : ∀ i j, H i j = conj (H j i))
    {W : α → ℝ} {x : α → ℂ} {q : α} (hw : W q = 1) (hx : x q = 0) (hs : sq W x = 1) :
    ∃ y z : α → ℂ, sq W y = 1 ∧ sq W z = 1 ∧ intensity y = intensity z ∧
      expectation H y - expectation H z = 2 * (read (fun i => H i q) x).re := by
  let a := Real.sqrt (1/2)
  have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hp := (sq_add_delta hx hw).trans (congrArg (· + 1) hs)
  have hm : sq W (x - delta q) = 1 + 1 := by
    simpa only [sq,intensity_plus_minus hx] using hp
  refine ⟨fun i => (a:ℂ)*(x+delta q) i,fun i => (a:ℂ)*(x-delta q) i,?_,?_,?_,?_⟩
  · rw [sq_scale,ha,hp]
    norm_num
  · rw [sq_scale,ha,hm]
    norm_num
  · funext i
    simp only [intensity,norm_mul,mul_pow,intensity_plus_minus hx]
  · rw [expectation_scale,expectation_scale,ha,← mul_sub,expectation_difference H hh]
    ring

theorem after_diagonal (H : α → α → ℂ) (hh : ∀ i j, H i j = conj (H j i))
    {W : α → ℝ} {x : α → ℂ} {q : α} (hw : W q = 1) (hx : x q = 0) (hs : sq W x = 1)
    {B : ℝ} (hb : B < (read (fun i => H i q) x).re) (offset : (α → ℝ) → ℝ) :
    ∃ y : α → ℂ, sq W y = 1 ∧ B < |expectation H y - offset (intensity y)| := by
  obtain ⟨y,z,hy,hz,hi,he⟩ := opposite_phases H hh hw hx hs
  by_contra! hn
  have h₁ := (abs_le.mp (hn y hy)).2
  have h₂ := (abs_le.mp (hn z hz)).1
  rw [hi] at h₁
  linarith only [h₁,h₂,he,hb]

#print axioms expectation_difference
#print axioms opposite_phases
#print axioms after_diagonal

end ADM.Quantum.TorusForm
