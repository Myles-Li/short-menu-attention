import TV
import Witness

noncomputable section
open Finset
namespace Menu
namespace Example
abbrev Heads (I : Type) := Option (Option (Option I))
variable {I X : Type} [DecidableEq X]

def leader (d : ℝ) : Row (Heads I)
  | some none => 1/2+d
  | some (some none) => 1/2-2*d
  | some (some (some none)) => 1/2+d
  | _ => 1/2

def tail (z : ℝ) : Row (Heads I)
  | some none => z
  | some (some (some none)) => 3*z
  | _ => 2*z

def scores (u v : X) (d z : ℝ) (x : X) : Row (Heads I) :=
  if x=u then leader d else if x=v then leader (-d) else tail z

lemma swap {u v : X} (uv : u ≠ v) (d z : ℝ) :
    scores (I:=I) u v d z = scores v u (-d) z := by
  funext x
  by_cases xu : x=u
  · simp [scores,xu,uv]
  simp [scores,xu]

lemma positive {u v : X} (d z : ℝ) (dp : 0 < d) (du : d ≤ 1/8) (zp : 0 < z) :
    ∀ x i, 0 < scores (I:=I) u v d z x i := by
  intro x i
  rcases i with _|(_|(_|(_|i))) <;>
    simp only [scores] <;> split_ifs <;> simp only [leader,tail] <;> linarith

lemma mass {u v : X} (uv : u ≠ v) (S : Finset X) (d z : ℝ) (i : Option (Heads I)) :
    M (scores u v d z) S i =
    (if u ∈ S then leader d i else 0) + (if v ∈ S then leader (-d) i else 0) +
    tail (((S \ {u,v}).card:ℝ)*z) i := by
  unfold M
  rw [eval_row]
  let B := S ∩ {u,v}
  have eq : S \ B = S \ {u,v} := by ext x; simp [B]
  rw [← sum_sdiff (show B ⊆ S from inter_subset_left),eq]
  have h : ∑ x ∈ S \ {u,v}, scores u v d z x i = tail (((S \ {u,v}).card:ℝ)*z) i := by
    rw [sum_congr rfl (g:=fun _ => tail z i) (fun x hx => by
      have m := (mem_sdiff.mp hx).2
      simp only [mem_insert,mem_singleton,not_or] at m
      simp [scores,m.1,m.2]),sum_const,nsmul_eq_mul]
    rcases i with _|(_|(_|(_|i))) <;> simp only [tail] <;> ring
  rw [h,add_comm]
  congr 1
  have b : B = (if u ∈ S then {u} else ∅) ∪ (if v ∈ S then {v} else ∅) := by
    split_ifs <;> ext x <;> simp [B] <;> grind

  rw [b]
  split_ifs <;> simp [scores,uv,Ne.symm uv]

variable [Fintype I]

lemma diff {u v : X} (uv : u ≠ v) (S : Finset X) (us : u ∈ S) (d z : ℝ) (ad : |d| ≤ 1/8) (zp : 0 ≤ z) :
    let y := ((S \ {u,v}).card:ℝ)*z
    discrepancy (scores (I:=I) u v d z) S u =
      if v ∈ S then strong d y - 3*(1/2)/(1+2*y)
      else -(oneMass d y - 3*(2*y)/(1/2+2*y)) := by
  dsimp only
  unfold discrepancy
  simp only [Fintype.sum_option, mass uv,if_pos us]
  by_cases vs : v ∈ S
  · simp only [if_pos vs,scores,if_true,leader,tail,sub_self,sum_const_zero,strong]
    ring_nf
  · simp only [if_neg vs,scores,if_true,add_zero,leader,tail,sub_self,sum_const_zero,oneMass]
    have h (x t : ℝ) (a : x+t ≠ 0) : x/(x+t) = 1-t/(x+t) := by field_simp; ring
    have nz : 0 ≤ ((S \ {u,v}).card:ℝ)*z := by positivity
    rw [abs_le] at ad
    let w := ((S \ {u,v}).card:ℝ)*z
    change 0 ≤ w at nz
    rw [h (1/2+d) w (by linarith),h (1/2-2*d) (2*w) (by linarith),
      h (1/2+d) (3*w) (by linarith),h (1/2) (2*w) (by linarith)]
    ring

lemma small {u v : X} (uv : u ≠ v) (S : Finset X) (us : u ∈ S)
    (d z a : ℝ) (dp : 0 < d) (du : d ≤ 1/8) (ad : |a| ≤ d) (zp : 0 ≤ z)
    (sz : S.card*z ≤ d^2) :
    |discrepancy (scores (I:=I) u v a z) S u| ≤ 800*d^4 := by
  let w := ((S \ {u,v}).card:ℝ)*z
  have cap : w ≤ d^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) zp).trans sz
  have b := ((sharp d dp du).1 w (by unfold w; positivity) cap).1 a ad
  rw [diff uv S us a z (ad.trans du) zp]
  split
  · exact b.2
  · rw [abs_neg]; exact b.1

lemma group {u v : X} (w : X → Row I)
    (pos : ∀ x i, 0 < w x i) (S : Finset X) (ns : S.Nonempty)
    (same : ∀ x ∈ S \ {u,v}, ∀ y ∈ S \ {u,v}, w x = w y) (c : ℝ) (cp : 0 ≤ c)
    (hc : ∀ x ∈ S ∩ {u,v}, |discrepancy w S x| ≤ c) :
    (∑ x ∈ S, |discrepancy w S x|) ≤ 4*c := by
  let B := S ∩ {u,v}
  let f := discrepancy w S
  have total : ∑ x ∈ S, f x = 0 := by
    unfold f discrepancy
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← eval_row]
    simp only [← div_eq_mul_inv]
    change M w S (some i)/M w S (some i)-M w S none/M w S none=0
    rw [div_self (mp w pos ns _).ne',div_self (mp w pos ns _).ne',sub_self]
  have bs : B ⊆ S := inter_subset_left
  have cost : ∑ x ∈ B, |f x| ≤ 2*c := by
    apply (sum_le_sum hc).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ cp
    have hc' : B.card ≤ 2 := (card_le_card (show B ⊆ {u,v} from inter_subset_right)).trans
      (by simpa using card_insert_le u ({v} : Finset X))
    exact_mod_cast hc'
  have eq : S \ B = S \ {u,v} := by ext x; simp [B]
  have tailabs : ∑ x ∈ S \ B, |f x| = |∑ x ∈ S \ B, f x| := by
    rw [eq]
    by_cases hn : (S \ {u,v}).Nonempty
    · obtain ⟨y,hy⟩ := hn
      have a (x) (hx : x ∈ S \ {u,v}) : f x = f y := by
        unfold f discrepancy
        rw [same x hx y hy]
      rw [sum_congr rfl a, sum_congr rfl (fun x hx => congrArg abs (a x hx))]
      simp [nsmul_eq_mul,abs_mul]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  rw [← sum_sdiff bs] at total ⊢
  rw [← eq_neg_iff_add_eq_zero] at total
  change (∑ x ∈ S \ B, |f x|) + (∑ x ∈ B, |f x|) ≤ _
  rw [tailabs,total,abs_neg]
  linarith [abs_sum_le_sum_abs f B]

/-- Uniform worst-case family. The student may choose v by a tie.
   For N ordinary items use z=1/N and choose d^2 ≥ m/N.
   The number of additional neutral heads is arbitrary. -/
theorem table [Fintype X] {u v : X} (uv : u ≠ v) (m : ℕ) (d z : ℝ)
    (dp : 0 < d) (du : d ≤ 1/8) (zp : 0 < z) (zu : z ≤ 1/12)
    (sz : m*z ≤ d^2) (full : ((univ \ {u,v}).card:ℝ)*z = 1) :
    let w := scores (I:=I) u v d z
    let H := (Fintype.card (Heads I):ℝ)
    (∀ x i, 0 < w x i) ∧
    (∀ S : Finset X, S.Nonempty → S.card ≤ m → tv w S ≤ 1600*d^4/H) ∧
    (∀ Y : Finset X, Y.card = 1 → M w Y none ≤ M w {v} none) ∧
    (∀ Y : Finset X, Y.card = 1 → coverage w univ Y ≤ coverage w univ {u}) ∧
    d/6/H ≤ coverage w univ {u} - coverage w univ {v} := by
  let w := scores (I:=I) u v d z
  have pos : ∀ x i, 0 < w x i := positive d z dp du zp
  have hp : 0 < (Fintype.card (Heads I):ℝ) := by exact_mod_cast Fintype.card_pos
  have a := diff (I:=I) uv univ (mem_univ u) d z (by rwa [abs_of_pos dp]) zp.le
  have b := diff (I:=I) (Ne.symm uv) univ (mem_univ v) (-d) z
    (by rwa [abs_neg,abs_of_pos dp]) zp.le
  rw [← swap uv] at b
  simp only [mem_univ,if_true,pair_comm v u,full] at a b
  have gap : d/6 ≤ Full w univ {u}-Full w univ {v} := by
    have h : ∀ x, discrepancy w univ x =
        Full w univ {x} - ∑ _ : Heads I, w x none / M w univ none := by
      intro x
      unfold discrepancy Full
      rw [sum_sub_distrib]
      simp only [M,sum_singleton]
    have eq : w u none = w v none := by unfold w; simp [scores,leader,Ne.symm uv]
    change discrepancy w _ _ = _ at a b
    rw [h,eq] at a
    rw [h] at b
    linarith [(sharp d dp du).2]
  refine ⟨pos,?_,?_,?_,?_⟩
  · intro S ns sm
    have same : ∀ x ∈ S \ {u,v}, ∀ y ∈ S \ {u,v}, w x = w y := by
      intro x hx y hy
      have a' := (mem_sdiff.mp hx).2
      have b' := (mem_sdiff.mp hy).2
      simp only [mem_insert,mem_singleton,not_or] at a' b'
      simp [w,scores,a'.1,a'.2,b'.1,b'.2]
    have h : ∀ x ∈ S ∩ {u,v}, |discrepancy w S x| ≤ 800*d^4 := by
      intro x hx
      have len := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) zp.le).trans sz
      simp only [mem_inter,mem_insert,mem_singleton] at hx
      rcases hx with ⟨hmem,rfl|rfl⟩
      · exact small uv S hmem d z d dp du (by rw [abs_of_pos dp]) zp.le len
      · unfold w
        rw [swap uv]
        exact small (Ne.symm uv) S hmem d z (-d) dp du (by rw [abs_neg,abs_of_pos dp]) zp.le len
    have t := group w pos S ns same _ (by positivity) h
    change tv w S ≤ _
    unfold tv
    apply (div_le_div_of_nonneg_right t (by positivity : (0:ℝ) ≤ 2*Fintype.card (Heads I))).trans_eq
    ring
  · intro Y h
    obtain ⟨x,rfl⟩ := card_eq_one.mp h
    change M w _ _ ≤ M w _ _
    simp only [w,M,sum_singleton,scores,if_true,if_neg (Ne.symm uv)]
    split_ifs <;> simp only [leader,tail] <;> linarith
  · intro Y h
    obtain ⟨x,rfl⟩ := card_eq_one.mp h
    apply div_le_div_of_nonneg_right _ hp.le
    by_cases xv : x = v
    · subst x
      linarith
    apply sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (mp w pos (univ_nonempty_iff.mpr ⟨u⟩) _).le
    by_cases xu : x = u
    · rw [xu]
    rcases i with _|(_|(_|i)) <;> simp [M,scores,xu,xv,leader,tail] <;> linarith
  · unfold coverage
    rw [← sub_div]
    exact div_le_div_of_nonneg_right gap hp.le

#print axioms table

/-- For any m ≥ 1 and D ≥ 8, n=m D²+2 realizes amplification D³/9600
    against an explicit positive tolerance. There are h+3 heads. -/
theorem scaled (m D h : ℕ) (mp' : 1 ≤ m) (big : 8 ≤ D) :
    let Y := Fin (m*D^2+2)
    let J := Heads (Fin h)
    let e := 1600*(1/(D:ℝ))^4/(Fintype.card J:ℝ)
    ∃ (w : Y → Row J) (A Z : Finset Y),
     (∀ x i, 0 < w x i) ∧ A.card = 1 ∧ Z.card = 1 ∧ 0 < e ∧
     (∀ S : Finset Y, S.Nonempty → S.card ≤ m → tv w S ≤ e) ∧
     (∀ T : Finset Y, T.card = 1 → M w T none ≤ M w Z none) ∧
     (∀ T : Finset Y, T.card = 1 → coverage w univ T ≤ coverage w univ A) ∧
     e*D^3/9600 ≤ coverage w univ A - coverage w univ Z := by
  let Y := Fin (m*D^2+2)
  let u : Y := ⟨0,by omega⟩
  let v : Y := ⟨1,by omega⟩
  have uv : u ≠ v := by intro h; have q := congrArg Fin.val h; contradiction
  have dp : (8:ℝ) ≤ D := by exact_mod_cast big
  have mp0 : (1:ℝ) ≤ m := by exact_mod_cast mp'
  have dm : (0:ℝ) < D := by linarith
  have mm : (0:ℝ) < m := by linarith
  have size : (univ \ {u,v}).card = m*D^2 := by
    have b := card_sdiff_add_card_eq_card (subset_univ ({u,v} : Finset Y))
    rw [card_pair uv,card_univ,Fintype.card_fin] at b
    omega
  have zz : (12:ℝ) ≤ m*(D:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right mp0 (sq_nonneg (D:ℝ))]
  have b := table (I:=Fin h) uv m (1/D) (1/(m*(D:ℝ)^2))
    (by positivity) (by apply one_div_le_one_div_of_le (by norm_num) dp)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) zz)
    (by exact le_of_eq (by field_simp))
    (by rw [size]; push_cast; field_simp)
  have p : 0 < (Fintype.card (Heads (Fin h)):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨scores u v (1/D) (1/(m*(D:ℝ)^2)),{u},{v},b.1,card_singleton _,card_singleton _,
    ?_,b.2.1,b.2.2.1,b.2.2.2.1,?_⟩
  · positivity
  · apply le_trans _ b.2.2.2.2
    exact le_of_eq (by field_simp; ring)

#print axioms scaled
end Example
end Menu
