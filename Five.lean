import Pivot
namespace Menu
/-- Expanded forms for the centered five-leader subspace.
    The squared radical coefficients are included after summing the signs. -/
theorem five_forms (z r p q : ℝ) :
    let A := z+4*r/3
    let B := z-4*r/3
    let c : ℝ := 21/10
    let x := 20*z^2+4*r^2+2*p^2+2*q^2
    let y := -60*z^3+12*z*r^2+6*(z+r)*p^2+6*(z-r)*q^2
    2*A+2*B+2*z-6*z=0 ∧ 2*A+2*B+8*z-12*z=0 ∧
    2*(A^2+B^2+c*p^2+c*q^2+z^2+29*r^2/45)+36*z^2=c*x ∧
    2*(A^3+B^3+3*c*(A*p^2+B*q^2)+z^3+3*z*29*r^2/45)-216*z^3=
      c*(4*y/3-z*x) := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem five_cancellation (s u : ℝ) (hs : 0 < s) :
    (21/10)*(u/12)*(s-s^2/5)/s^3-
    (21/10)*(2*u/24)*(1-s/5)/s^2=0 := by
  field_simp
  ring

theorem five_slope : ((4:ℝ)/6+2/9-6/7)/4/7=1/882 := by norm_num
#print axioms five_forms
#print axioms five_cancellation
#print axioms five_slope
end Menu
