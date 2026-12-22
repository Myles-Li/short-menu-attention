import Pivot

namespace Menu

/-- All moments for either orientation of a pair. Use a = sqrt(2/3).
    A change of variables is unnecessary because swapping the leaders
    permutes the first two rows. -/
theorem pair_moments (a : ℝ) (ha : a^2 = 2/3) :
    let x := (a+1)/2
    let y := (a-1)/2
    let z := a/2
    x+y+z=3*a/2 ∧ x+y+4*z=3*a ∧ x^2+y^2+z^2=1 ∧
      x*y+y*x+z^2=0 ∧ x^3+y^3+z^3=a ∧ x^2*y+y^2*x+z^3=0 ∧
      2*(3*a/4)^2*(4/3)=1 ∧ 2*(3*a/4)^3*(4/3)^2=a := by
  dsimp
  have hc : a^3 = (2/3)*a := by rw [pow_succ,ha]
  refine ⟨by ring,by ring,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem pair_gain (v : ℝ) (hv : 0 < v) :
    0 < 1/(v+1)+(1/2)/(v+4)-(3/2)/(v+2) := by
  have h : 1/(v+1)+(1/2)/(v+4)-(3/2)/(v+2) = 3/((v+1)*(v+2)*(v+4)) := by
    field_simp
    ring
  rw [h]
  positivity

/-- Exact expansion with a fourth-order remainder. -/
theorem expansion (V d x y : ℝ) (hp : 0 < V) (hh : 0 < V+d*y) :
    (1+d*x)/(V+d*y) = 1/V +
      d*(V*x-y)*(V^2-d*y*V+d^2*y^2)/V^4 -
      d^4*y^3*(V*x-y)/(V^4*(V+d*y)) := by
  field_simp
  ring
#print axioms pair_moments
#print axioms pair_gain
#print axioms expansion
end Menu
