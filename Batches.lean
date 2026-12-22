import Fusion
noncomputable section
open Finset
namespace Menu

/-- One inequality for all non-pivot blocks. The residual over the
    shared core is represented by the 1 in each denominator. -/
theorem outside {J : Type} (B : Finset J) (t s : J → ℝ)
    (tp : ∀ j ∈ B, 0 ≤ t j) (sp : ∀ j ∈ B, 0 ≤ s j) :
    (∑ j ∈ B, |t j/(1+∑ l ∈ B,t l)-s j/(1+∑ l ∈ B,s l)|) ≤
      2*∑ j ∈ B, |t j-s j| := by
  let T := ∑ l ∈ B, t l
  let S := ∑ l ∈ B, s l
  have hp : 0 ≤ T := sum_nonneg tp
  have hq : 0 ≤ S := sum_nonneg sp
  have one (j) (hj : j ∈ B) :
      |t j/(1+T)-s j/(1+S)| ≤ |t j-s j|+s j*(|S-T|/((1+S)*(1+T))) := by
    have e : t j/(1+T)-s j/(1+S) =
        (t j-s j)/(1+T)+s j*((S-T)/((1+S)*(1+T))) := by field_simp; ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+T),abs_mul,abs_of_nonneg (sp j hj),
      abs_div,abs_of_pos (by positivity : 0 < (1+S)*(1+T))]
    exact add_le_add_left (div_le_self (abs_nonneg _) (by linarith)) _
  have b := sum_le_sum one
  rw [sum_add_distrib,← sum_mul] at b
  apply b.trans
  rw [two_mul]
  apply add_le_add (le_refl _)
  have u : |S-T| ≤ ∑ j ∈ B, |t j-s j| := by
    rw [abs_sub_comm]
    unfold T S
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  change S * _ ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_comm S]
  exact mul_le_mul u (by nlinarith) (by positivity) (by positivity)

theorem batch_sum {I J : Type} [Fintype I] (B : Finset J) (d p : J → I → ℝ)
    (q : J → ℝ) (e r : ℝ) (ep : 0 ≤ e)
    (base : ∀ j ∈ B, |∑ i, d j i| ≤ e)
    (dev : ∀ j ∈ B, ∀ i, |d j i| ≤ r)
    (qp : ∀ j ∈ B, 0 ≤ q j) (mass : ∑ j ∈ B, q j ≤ 1) :
    (∑ j ∈ B, ∑ i, d j i*p j i) ≤
      e+r*(∑ j ∈ B, ∑ i, |p j i-q j|) := by
  have bound (j) (hj : j ∈ B) :
      (∑ i, d j i*p j i) ≤ e*q j+r*(∑ i, |p j i-q j|) := by
    have u := mul_le_mul_of_nonneg_right ((abs_le.mp (base j hj)).2) (qp j hj)
    apply le_trans _ (add_le_add u (le_refl _))
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have b := mul_le_mul_of_nonneg_right (dev j hj i) (abs_nonneg (p j i-q j))
    rw [← abs_mul] at b
    linarith [(abs_le.mp b).2]
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  gcongr
  exact mul_le_of_le_one_right ep mass
#print axioms outside
#print axioms batch_sum
end Menu
