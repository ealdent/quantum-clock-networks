import Frontiers.path_capacity.extensions.ClockLength

/-! Combine equal energies before computing the entropy or counting levels. Unoccupied eigenspaces cost nothing. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

def active : Finset ℝ := (univ.filter fun i => 0 < C.p i).image C.energy

theorem occupied {i} (h : 0 < C.p i) : C.energy i ∈ C.active :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem represents (e : C.active) : ∃ i, C.energy i = e.val ∧ 0 < C.p i := by
  obtain ⟨i,hi,h⟩ := mem_image.mp e.property
  exact ⟨i,h,(mem_filter.mp hi).2⟩

def mass (e : C.active) := ∑ i, if C.energy i = e.val then C.p i else 0

theorem mass_pos (e : C.active) : 0 < C.mass e := by
  obtain ⟨i,h,p⟩ := C.represents e
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,by simpa [h]⟩
  split <;> simp [C.pos]

theorem grouped (f : ℝ → ℝ) :
    (∑ e : C.active, C.mass e * f e.val) = ∑ i, C.p i * f (C.energy i) := by
  simp only [mass,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rcases (C.pos i).eq_or_lt with h|h
  · simp [← h]
  rw [← Finset.sum_subtype C.active (fun _ => Iff.rfl)
    (fun e => if C.energy i = e then C.p i * f e else 0)]
  simp [C.occupied h]

theorem mass_sum : ∑ e, C.mass e = 1 := by
  simpa only [mul_one,C.total] using C.grouped (fun _ => 1)

def shifted (e : C.active) : ℝ := (e.val - C.mean) / π

theorem square : (∑ e : C.active, C.mass e * (C.shifted e)^2) = (C.spread/π)^2 := by
  have h := C.grouped (fun x => (x-C.mean)^2)
  simp only [shifted,div_pow,← mul_div_assoc,← Finset.sum_div,h,spread,
    Real.sq_sqrt C.variance_pos]
  rfl

end
end PathClock.Clock
