import Moments
noncomputable section
namespace Menu
open Finset
variable {I : Type} [Fintype I]

lemma linear_band (d T : I → ℝ) (a b u v : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (hd : |∑ i, d i| ≤ u) (hx : |∑ i, d i*T i| ≤ v) :
    |∑ i, (a*d i-b*(d i*T i))| ≤ u+v := by
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a0, abs_of_nonneg b0]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) a1).trans hd)
    ((mul_le_of_le_one_left (abs_nonneg _) b1).trans hx)

lemma low (d t s L u : ℝ) (tp : 0 ≤ t) (sp : 0 ≤ s) (lp : 0 < L) (up : 0 < u)
    (cap : t ≤ 4*L*u^2) :
    |d/(1+t)-(1*d-(1/(1+s))*(d*t))| ≤ L*u*(t*d^2)+u*(t-s)^2 := by
  have eq : d/(1+t)-(1*d-(1/(1+s))*(d*t)) = d*t*(t-s)/((1+t)*(1+s)) := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < (1+t)*(1+s))]
  apply (div_le_self (abs_nonneg _) (by nlinarith : 1 ≤ (1+t)*(1+s))).trans
  have a := mul_le_mul_of_nonneg_right cap (sq_nonneg (t-s))
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*L*u) <;>
    linarith [mul_nonneg tp (sq_nonneg (2*L*u*d+(t-s))),
      mul_nonneg tp (sq_nonneg (2*L*u*d-(t-s)))]

lemma high (d t s u : ℝ) (tp : 0 ≤ t) (sp : 0 ≤ s) (cap : |d| ≤ u) :
    |d/(1+t)-((1+2*s)/(1+s)^2*d-(1/(1+s)^2)*(d*t))| ≤ u*(t-s)^2 := by
  have eq : d/(1+t)-((1+2*s)/(1+s)^2*d-(1/(1+s)^2)*(d*t)) =
      d*(t-s)^2/((1+t)*(1+s)^2) := by field_simp; ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < (1+t)*(1+s)^2)]
  have h : 1 ≤ (1+t)*(1+s)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  apply (div_le_self (abs_nonneg _) h).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (t-s))]
  exact mul_le_mul_of_nonneg_right cap (sq_nonneg _)

/-- Quarter-power correction. Constants and the number of heads may be
absorbed into L. Here u is the fourth root of the summed tolerance. -/
theorem fine (d T : I → ℝ) (S L u : ℝ)
    (tp : ∀ i, 0 ≤ T i) (sp : 0 ≤ S) (lp : 0 < L) (up : 0 < u)
    (base : |∑ i, d i| ≤ u^4) (mix : |∑ i, d i*T i| ≤ L*u^4)
    (cost : (∑ i, T i*d i^2) ≤ L*u^4)
    (varT : (∑ i, (T i-S)^2) ≤ L^2*u^4) :
    |∑ i, d i/(1+T i)| ≤ (1+L)*u^4+2*L^2*u^5 := by
  have dev (i) : |T i-S| ≤ L*u^2 := by
    have h := (single_le_sum (f:=fun j => (T j-S)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans varT
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith
  rw [add_mul,one_mul]
  by_cases small : S ≤ 2*L*u^2
  · have h := linear_band d T 1 (1/(1+S)) _ _ (by norm_num) le_rfl (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)) base mix
    apply squeeze _ _ (fun i => L*u*(T i*d i^2)+u*(T i-S)^2) _ _
      (fun i => low _ _ _ _ _ (tp i) sp lp up (by linarith [(abs_le.mp (dev i)).2,
        (by positivity : 0 ≤ L*u^2)])) h
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ L*u),
      mul_le_mul_of_nonneg_left varT up.le]
  · have h := linear_band d T ((1+2*S)/(1+S)^2) (1/(1+S)^2) _ _ (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith)) (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith)) base mix
    have cap (i) : |d i| ≤ u := by
      have t : L*u^2 ≤ T i := by linarith [(abs_le.mp (dev i)).1]
      have c := (single_le_sum (f:=fun j => T j*d j^2)
        (fun j _ => mul_nonneg (tp j) (sq_nonneg _)) (mem_univ i)).trans cost
      apply le_of_sq_le_sq _ up.le
      rw [sq_abs]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < L*u^2)
      linarith [mul_le_mul_of_nonneg_right t (sq_nonneg (d i))]
    apply squeeze _ _ (fun i => u*(T i-S)^2) _ _ (fun i => high _ _ _ _ (tp i) sp (cap i)) h
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left varT up.le,(by positivity : 0 ≤ L^2*u^5)]

theorem coarse (d T : I → ℝ) (e v : ℝ) (tp : ∀ i, 0 ≤ T i)
    (base : |∑ i, d i| ≤ e) (cost : (∑ i, T i*d i^2) ≤ v) :
    (|∑ i, d i/(1+T i)| - e) ≤ |∑ i, d i*T i/(1+T i)| ∧
    (∑ i, d i*T i/(1+T i))^2 ≤ (Fintype.card I:ℝ)*v/4 := by
  constructor
  · have eq (i) : d i/(1+T i) = d i-d i*T i/(1+T i) := by
      have := tp i
      field_simp
      ring
    simp_rw [eq,sum_sub_distrib]
    linarith [abs_sub (∑ i, d i) (∑ i, d i*T i/(1+T i))]
  · let f i := d i*T i/(1+T i)
    have bound (i) : (1:ℝ)*f i^2 ≤ T i*d i^2/4 := by
      unfold f
      have := tp i
      field_simp
      linarith [mul_nonneg (mul_nonneg (tp i) (sq_nonneg (d i))) (sq_nonneg (1-T i))]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
    have b := sum_le_sum (s:=univ) fun i _ => bound i
    simp only [one_mul,div_eq_mul_inv,← sum_mul] at b
    apply h.trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
#print axioms fine
#print axioms coarse
end Menu
