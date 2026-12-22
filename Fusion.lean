import Moments

noncomputable section
namespace Menu
open Finset
variable {I J : Type} [Fintype I]

lemma sum_div' (f : I → ℝ) (a : ℝ) : (∑ i, f i / a) = (∑ i, f i)/a := by
  simp only [div_eq_mul_inv,sum_mul]

lemma remainder (d t s r : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 1 ≤ r) :
    |d/(1+t)-(d-d*t/(1+s))| ≤ r*(t*d^2)+(t-s)^2/r := by
  have rp : 0 < r := by linarith
  have eq : d/(1+t)-(d-d*t/(1+s)) = d*t*(t-s)/((1+t)*(1+s)) := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < (1+t)*(1+s)),div_le_iff₀ (by positivity)]
  let z := (t-s)^2/r
  have zp : 0 ≤ z := by unfold z; positivity
  have ze : r*z = (t-s)^2 := mul_div_cancel₀ _ rp.ne'
  have h : |d*(t-s)| ≤ r*d^2+z := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ rp <;> nlinarith [sq_nonneg (r*d+(t-s)),sq_nonneg (r*d-(t-s))]
  rw [show d*t*(t-s)=d*(t-s)*t by ring,abs_mul,abs_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_right h ht).trans
  change _ ≤ (r*(t*d^2)+z)*_
  have tn := mul_nonneg ht (sq_nonneg d)
  have a := mul_nonneg rp.le tn
  have b := mul_nonneg (add_nonneg a zp) (show 0 ≤ (1+t)*s by positivity)
  linarith [mul_nonneg a ht]

def K (b : ℝ) := 1+C b+D b+V b

theorem fusion (B : Finset J) (x : I → ℝ) (t : J → I → ℝ) (p : ℝ) (s : J → ℝ)
    (b e r : ℝ) (bp : 0 ≤ b) (ep : 0 ≤ e) (hr : 1 ≤ r) (size : (B.card:ℝ) ≤ r^2)
    (tp : ∀ j ∈ B, ∀ i, 0 ≤ t j i) (sp : ∀ j ∈ B, 0 ≤ s j)
    (base : |∑ i, (x i-p)| ≤ e)
    (data : ∀ j ∈ B, (∑ i, (t j i-s j)^2) ≤ V b*e ∧
       |∑ i, (x i-p)*t j i| ≤ C b*e ∧
       (∑ i, t j i*(x i-p)^2) ≤ D b*e) :
    |∑ i, (x i-p)/(1+∑ j ∈ B, t j i)| ≤ K b*r^3*e := by
  let T i := ∑ j ∈ B, t j i
  let S := ∑ j ∈ B, s j
  have tn i : 0 ≤ T i := sum_nonneg fun j hj => tp j hj i
  have sn : 0 ≤ S := sum_nonneg sp
  have rp : 0 < r := by linarith
  have vp : 0 ≤ V b := by unfold V; positivity
  have cp : 0 ≤ C b := by unfold C; positivity
  have dp : 0 ≤ D b := by unfold D; positivity
  have h1 : |∑ i, (x i-p)*T i| ≤ r^2*(C b*e) := by
    unfold T
    simp only [mul_sum]
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun j hj => (data j hj).2.1).trans
    simpa using mul_le_mul_of_nonneg_right size (show 0 ≤ C b*e by positivity)
  have h2 : (∑ i, T i*(x i-p)^2) ≤ r^2*(D b*e) := by
    unfold T
    simp only [sum_mul]
    rw [sum_comm]
    apply (sum_le_sum fun j hj => (data j hj).2.2).trans
    simpa using mul_le_mul_of_nonneg_right size (show 0 ≤ D b*e by positivity)
  have h3 : (∑ i, (T i-S)^2) ≤ r^2*(r^2*(V b*e)) := by
    calc
      _ ≤ ∑ i, r^2*(∑ j ∈ B, (t j i-s j)^2) := by
        refine sum_le_sum fun i _ => ?_
        have h := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun j => t j i-s j)
        simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib] at h
        exact h.trans (mul_le_mul_of_nonneg_right size (sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum,sum_comm]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply (sum_le_sum fun j hj => (data j hj).1).trans
        simpa using mul_le_mul_of_nonneg_right size (show 0 ≤ V b*e by positivity)
  have h4 : |∑ i, ((x i-p)-(x i-p)*T i/(1+S))| ≤ e+r^2*(C b*e) := by
    rw [sum_sub_distrib,sum_div']
    apply (abs_sub _ _).trans
    apply add_le_add base
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+S)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans h1
  have h5 : (∑ i, (r*(T i*(x i-p)^2)+(T i-S)^2/r)) ≤ r^3*((D b+V b)*e) := by
    rw [sum_add_distrib,← mul_sum,sum_div']
    apply (add_le_add (mul_le_mul_of_nonneg_left h2 rp.le) (div_le_div_of_nonneg_right h3 rp.le)).trans
    exact le_of_eq (by field_simp)
  apply (squeeze _ _ _ _ _ (fun i => remainder (x i-p) (T i) S r (tn i) sn hr) h4 h5).trans
  have r2 : 1 ≤ r^2 := one_le_pow₀ hr
  have r3 : r^2 ≤ r^3 := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg r)]
  unfold K
  linarith [mul_le_mul_of_nonneg_right (r2.trans r3) ep,
    mul_le_mul_of_nonneg_right r3 (show 0 ≤ C b*e by positivity)]
end Menu
