import Mathlib.Data.Fintype.BigOperators
import Fusion

noncomputable section
namespace Menu
open Finset
variable {I J : Type} [Fintype I]

abbrev Row (I : Type) := Option I → ℝ

/-- Short-menu error on an event. The tolerance is in units of H times TV. -/
def Obs (a c : Row I) (e : ℝ) :=
  |∑ i : I, (a (some i)/c (some i)-a none/c none)| ≤ e

def Norms (B P : Finset J) (v : J → Row I) (b : ℝ) :=
  ∀ (l : Row I) (e : ℝ), 0 ≤ e →
    (∀ j ∈ P, |∑ i, l i * v j i| ≤ e) →
    ∀ j ∈ B, |∑ i, l i * v j i| ≤ b * e

theorem cap {B P : Finset J} {v : J → Row I} {b : ℝ}
    (h : Norms B P v b) (c : Row I)
    (pos : ∀ j ∈ B, ∀ i, 0 < v j i)
    (small : ∀ j ∈ P, ∀ i, 0 < v j i ∧ v j i ≤ c i)
    (cp : ∀ i, 0 < c i) (j) (hj : j ∈ B) (i) : v j i/c i ≤ b := by
  classical
  let l (k : Option I) : ℝ := if i = k then 1 else 0
  have ev (m) : (∑ k, l k * v m k) = v m i := by simp [l,ite_mul]
  have z := h l (c i) (cp i).le (fun m hm => by
    rw [ev, abs_of_pos (small m hm i).1]; exact (small m hm i).2) j hj
  rw [ev,abs_of_pos (pos j hj i)] at z
  exact (div_le_iff₀ (cp i)).mpr z

theorem predicted {B P : Finset J} {v : J → Row I} {b e : ℝ}
    (h : Norms B P v b) (c : Row I) (ep : 0 ≤ e)
    (small : ∀ j ∈ P, Obs (v j) c e) (j) (hj : j ∈ B) : Obs (v j) c (b*e) := by
  let l : Row I := fun k => match k with
    | none => -(Fintype.card I:ℝ)/c none
    | some i => 1/c (some i)
  have ev (m) : (∑ k, l k * v m k) =
      ∑ i : I, (v m (some i)/c (some i)-v m none/c none) := by
    rw [Fintype.sum_option, sum_sub_distrib]
    simp only [l,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,one_mul]
    simp_rw [show ∀ i : I, (c (some i))⁻¹ * v m (some i) =
      v m (some i) * (c (some i))⁻¹ from fun i => mul_comm _ _]
    ring
  have z := h l e ep (fun m hm => by rw [ev]; exact small m hm) j hj
  rw [ev] at z
  exact z

theorem local_bound (a c u : Row I) (e b : ℝ)
    (cp : ∀ i, 0 < c i) (ap : ∀ i, 0 ≤ a i) (ac : ∀ i, a i ≤ c i)
    (up : ∀ i, 0 < u i) (bound : ∀ i, u i/c i ≤ b)
    (ep : 0 ≤ e) (ha : Obs a c e) (hl : Obs u c e)
    (hu : Obs u (c+u) e) (hx : Obs a (c+u) e) (hd : Obs u (c-a+u) e) :
    let t (i : I) := u (some i)/c (some i)
    let s := u none/c none
    let d (i : I) := a (some i)/c (some i)-a none/c none
    (∑ i, (t i-s)^2) ≤ V b*e ∧ |∑ i, d i*t i| ≤ C b*e ∧
    (∑ i, t i*(d i)^2) ≤ D b*e := by
  have h0 (i) : 0 ≤ a i/c i := div_nonneg (ap i) (cp i).le
  have h1 (i) : a i/c i ≤ 1 := (div_le_one (cp i)).mpr (ac i)
  have h2 (i) : 0 < u i/c i := div_pos (up i) (cp i)
  have E (i) : u i/c i/(1+u i/c i) = u i/(c+u) i := by
    rw [Pi.add_apply]; have := cp i; have := up i; field_simp
  have F (i) : u i/c i/(1-a i/c i+u i/c i) = u i/(c-a+u) i := by
    rw [Pi.add_apply,Pi.sub_apply]; have := cp i; field_simp
  have G (i) : (a i/c i-a none/c none)/(1+u i/c i) =
      (a i/(c+u) i-a none/(c+u) none) +
      (a none/c none)*(u i/(c+u) i-u none/(c+u) none) := by
    simp only [Pi.add_apply]
    have := cp i; have := up i; have := cp none; have := up none
    field_simp
    ring
  apply moments (fun i : I => a (some i)/c (some i)) (fun i : I => u (some i)/c (some i))
    (a none/c none) (u none/c none) b e (fun i => h0 _) (fun i => h1 _)
    (fun i => h2 _) (fun i => bound _) (h0 _) (h1 _) (h2 _) (bound _) ep ha hl
  · simp only [E]; exact hu
  · simp only [G,sum_add_distrib,← mul_sum]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (h0 none),two_mul]
    exact add_le_add hx ((mul_le_of_le_one_left (abs_nonneg _) (h1 _)).trans hu)
  · simp only [F]; exact hd

lemma Obs.mono {a c : Row I} {e f : ℝ} (h : Obs a c e) (hef : e ≤ f) : Obs a c f := le_trans h hef

theorem centered (a c : Row I) (B : Finset J) (v : J → Row I) (e b r : ℝ)
    (cp : ∀ i, 0 < c i) (ap : ∀ i, 0 ≤ a i) (ac : ∀ i, a i ≤ c i)
    (up : ∀ j ∈ B, ∀ i, 0 < v j i) (bound : ∀ j ∈ B, ∀ i, v j i/c i ≤ b)
    (ep : 0 ≤ e) (bp : 0 ≤ b) (hr : 1 ≤ r) (sz : (B.card:ℝ) ≤ r^2)
    (ha : Obs a c e) (hl : ∀ j ∈ B, Obs (v j) c e)
    (hu : ∀ j ∈ B, Obs (v j) (c+v j) e)
    (hx : ∀ j ∈ B, Obs a (c+v j) e) (hd : ∀ j ∈ B, Obs (v j) (c-a+v j) e) :
    |∑ i : I, ((a (some i)/c (some i)-a none/c none)/
      (1+∑ j ∈ B, v j (some i)/c (some i)))| ≤ K b*r^3*e := by
  exact fusion B (fun i => a (some i)/c (some i)) (fun j i => v j (some i)/c (some i))
    (a none/c none) (fun j => v j none/c none) b e r bp ep hr sz
    (fun j hj i => (div_pos (up j hj _) (cp _)).le)
    (fun j hj => (div_pos (up j hj _) (cp _)).le) ha
    (fun j hj => local_bound a c (v j) e b cp ap ac (up j hj) (bound j hj) ep
      ha (hl j hj) (hu j hj) (hx j hj) (hd j hj))

omit [Fintype I] in
lemma eval_row (B : Finset J) (v : J → Row I) (i : Option I) :
    (∑ j ∈ B, v j) i = ∑ j ∈ B, v j i := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert j B h ih => rw [sum_insert h,sum_insert h,Pi.add_apply,ih]

theorem actual (a c : Row I) (B : Finset J) (v : J → Row I) (e b r : ℝ)
    (cp : ∀ i, 0 < c i) (ap : ∀ i, 0 ≤ a i) (ac : ∀ i, a i ≤ c i)
    (up : ∀ j ∈ B, ∀ i, 0 < v j i) (bound : ∀ j ∈ B, ∀ i, v j i/c i ≤ b)
    (ep : 0 ≤ e) (bp : 0 ≤ b) (hr : 1 ≤ r) (sz : (B.card:ℝ) ≤ r^2)
    (ha : Obs a c e) (hl : ∀ j ∈ B, Obs (v j) c e)
    (hu : ∀ j ∈ B, Obs (v j) (c+v j) e)
    (hx : ∀ j ∈ B, Obs a (c+v j) e) (hd : ∀ j ∈ B, Obs (v j) (c-a+v j) e) :
    |∑ i : I, (a (some i)/(c+∑ j ∈ B, v j) (some i) -
       (a none/c none)*(c (some i)/(c+∑ j ∈ B, v j) (some i)))| ≤ K b*r^3*e := by
  apply le_trans _ (centered a c B v e b r cp ap ac up bound ep bp hr sz ha hl hu hx hd)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply,eval_row]
  simp only [div_eq_mul_inv,← sum_mul]
  have := cp (some i)
  have := cp none
  have ht : 0 ≤ ∑ j ∈ B, v j (some i) := sum_nonneg fun j hj => (up j hj _).le
  field_simp
end Menu
