import Frontiers.path_capacity.extensions.Contacts

/-! Every interior point reached from the initial endpoint spends the
same positive amount of the second moment. Endpoint amounts are half. -/
namespace PathContact
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : Data E}

def spend (d : Data E) (t : ℝ) : ℝ := d.p t * ‖d.h t‖^2

def cost (d : Data E) : ℝ := 2*d.b^2/d.p 0

def Leaves (d : Data E) (t : ℝ) : Prop :=
  t ∈ d.S ∧ t < d.L ∧ inner ℝ (d.v t) (d.h t) = -(d.b/d.p 0)

def Interior (d : Data E) (t : ℝ) : Prop :=
  Leaves d t ∧ 0 < t ∧ 0 < d.p t ∧ spend d t = cost d ∧
    ‖d.u t - d.v t‖^2 = 2*d.p t/d.p 0

theorem initial (h : Laws d) : 0 < d.p 0 ∧ Leaves d 0 ∧ spend d 0 = d.b^2/d.p 0 := by
  have jump := h.jump 0 h.first
  rw [h.start, zero_sub, smul_neg, ← neg_smul] at jump
  obtain ⟨m,k⟩ := PathFlux.launch _ _ _ _ (h.out_unit 0 h.first h.length) jump
  have hp : 0 < d.p 0 := by
    apply lt_of_le_of_ne (h.mass 0 h.first)
    intro e
    rw [← e, zero_mul] at k
    linarith [h.pressure]
  refine ⟨hp,⟨h.first,h.length,?_⟩,?_⟩
  · rw [← neg_div, eq_div_iff hp.ne', mul_comm]
    exact k
  · rw [spend, eq_div_iff hp.ne']
    linear_combination m

theorem cost_pos (h : Laws d) : 0 < cost d :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos h.pressure)) (initial h).1

theorem advance (h : Laws d) {t : ℝ} (e : Leaves d t) : ∃ z, Next d t z := by
  have neg : 2*inner ℝ (d.v t) (d.h t) < 0 := by
    rw [e.2.2]
    linarith [div_pos h.pressure (initial h).1]
  obtain ⟨z,hz,lt,m⟩ := successor h.compact h.last e.2.1 h.zero e.1 (h.right t e.1 e.2.1) neg
  exact ⟨z,e.1,hz,lt,m⟩

theorem arrive (h : Laws d) {t z : ℝ} (e : Leaves d t) (next : Next d t z) :
    inner ℝ (d.u z) (d.h z) = d.b / d.p 0 := by
  have neg : inner ℝ (d.v t) (d.h t) < 0 := by
    rw [e.2.2]
    exact neg_neg_of_pos (div_pos h.pressure (initial h).1)
  rw [reflect h next neg, e.2.2, neg_neg]

theorem turn (h : Laws d) {t z : ℝ} (e : Leaves d t) (next : Next d t z)
    (lt : z < d.L) : Interior d z := by
  have hz := next.2.1
  have pos := lt_of_le_of_lt (h.range e.1).1 next.2.2.1
  have up := arrive h e next
  have hp := PathFlux.contact_forced _ _ _ _ _ (h.mass z hz) h.pressure
    (up.symm ▸ div_pos h.pressure (initial h).1) (nonpos h hz lt) (h.jump z hz)
  obtain ⟨a,b⟩ := PathFlux.equal_norm_turn _ _ _ _ _ hp
    (h.in_unit _ hz pos) (h.out_unit _ hz lt) (h.jump z hz)
  have flux : d.p z * ‖d.h z‖^2 = 2*d.b^2/d.p 0 := by rw [← a,up]; ring
  refine ⟨⟨hz,lt,?_⟩,pos,hp,flux,PathFlux.turn_cost _ _ _ _ _ _ h.pressure flux (h.jump z hz)⟩
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ)<2) h.pressure).ne'
  rw [← up]
  linarith

theorem terminal (h : Laws d) {t : ℝ} (e : Leaves d t) (next : Next d t d.L) :
    d.p d.L = d.p 0 ∧ spend d d.L = d.b^2/d.p 0 := by
  have up := arrive h e next
  have jump := h.jump d.L h.last
  rw [h.stop, sub_zero] at jump
  have unit := h.in_unit d.L h.last h.length
  have a := congrArg (fun x => inner ℝ (d.u d.L) x) jump
  have b := congrArg (fun x => inner ℝ x (d.h d.L)) jump
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, unit, up, one_pow, mul_one] at a
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, up] at b
  constructor
  · apply mul_right_cancel₀ (div_pos h.pressure (initial h).1).ne'
    rw [a, mul_div_cancel₀ _ (initial h).1.ne']
  · rw [spend,b]
    ring

end
end PathContact
