import Pivot
noncomputable section
namespace Menu
open Finset

variable {J : Type}

/-- Linear extrapolation after centering the comparison of two events.
    No conditioning or bounded odds. -/
theorem two (B : Finset J) (a b e : ℝ) (x y : J → ℝ)
    (ep : 0 ≤ e) (hx : ∀ j ∈ B, 0 ≤ x j) (hy : ∀ j ∈ B, 0 ≤ y j)
    (base : |a+b| ≤ e)
    (step : ∀ j ∈ B, |a/(1+x j)+b/(1+y j)| ≤ e) :
    |a/(1+∑ j ∈ B,x j)+b/(1+∑ j ∈ B,y j)| ≤ (1+2*B.card)*e := by
  let X := ∑ j ∈ B,x j
  let Y := ∑ j ∈ B,y j
  have xp : 0 ≤ X := sum_nonneg hx
  have yp : 0 ≤ Y := sum_nonneg hy
  let F := (1+X)*(1+Y)
  have fp : 1 ≤ F := by unfold F; nlinarith
  have fe := le_mul_of_one_le_right ep fp
  have inc (j) (hj : j ∈ B) : |a*y j+b*x j| ≤ 2*(e*F) := by
    have u := hx j hj
    have v := hy j hj
    have eq : a*y j+b*x j =
        (a/(1+x j)+b/(1+y j))*((1+x j)*(1+y j))-(a+b) := by field_simp; ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < (1+x j)*(1+y j)),two_mul]
    apply add_le_add _ (base.trans fe)
    apply mul_le_mul (step j hj) _ (by positivity) ep
    unfold F
    gcongr
    · exact single_le_sum hx hj
    · exact single_le_sum hy hj
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum inc)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at h
  have eq : a/(1+X)+b/(1+Y) = ((a+b)+(a*Y+b*X))/F := by
    unfold F
    field_simp
    ring
  change |a/(1+X)+b/(1+Y)| ≤ _
  have f0 : 0 < F := by linarith
  rw [eq,abs_div,abs_of_pos f0,div_le_iff₀ f0]
  apply (abs_add_le _ _).trans
  change |a*Y+b*X| ≤ _ at h
  linarith
#print axioms two
end Menu
