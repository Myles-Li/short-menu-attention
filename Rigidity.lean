import Pivot
namespace Menu

/-- Cubic obstruction to extending the four-head template.
    q is the number of ordinary leaders distinct from the special one. -/
theorem rigidity (x y v q : ℝ) (qp : 0 < q)
    (first : x+y+q*v=1)
    (second : x^2+y^2+q*v^2=2*v+1)
    (third : x^3+y^3+q*v^3=3*v^2+3*v+1) :
    v=0 ∧ ((x=0 ∧ y=1) ∨ (x=1 ∧ y=0)) := by
  have key : v^2*(q+1)*(q+2)*(q*v-3)=0 := by
    have ey : y = 1-q*v-x := by linarith
    rw [ey] at second third
    have t := congrArg (fun r : ℝ => (3-3*q*v)*r) second
    linarith only [third,t]
  have f : v = 0 := by
    by_contra h
    have h2 : 0 < v^2*(q+1)*(q+2) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero h) (by linarith)) (by linarith)
    have b := (mul_eq_zero.mp key).resolve_left h2.ne'
    have vp : 0 < v := pos_of_mul_pos_right (by linarith : 0 < q*v) qp.le
    have e : x+y = -2 := by linarith
    have w : q*v^2 = 3*v := by rw [sq, ← mul_assoc, sub_eq_zero.mp b]
    nlinarith [sq_nonneg (x-y), congrArg (fun t : ℝ => t^2) e]
  refine ⟨f,?_⟩
  rw [f] at first second
  have p : x*y=0 := by nlinarith [congrArg (fun t : ℝ => t^2) first]
  rcases mul_eq_zero.mp p with hx|hy
  · exact Or.inl ⟨hx,by linarith⟩
  · exact Or.inr ⟨by linarith,hy⟩
#print axioms rigidity
end Menu
