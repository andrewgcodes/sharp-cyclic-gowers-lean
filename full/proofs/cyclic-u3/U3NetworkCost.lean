import U3NetworkGrowth

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G] {A : Finset G} {X Y : Law G}
variable {a n l k : ℕ}

lemma log_bounds : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  have hi := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hi
  constructor <;> linarith

lemma On.sum_H (ha : A.Nonempty) (h : len (A+A) ≤ (2:ℝ)^(a*n) * len A)
    (hx : On A X) (hy : On A Y) :
    (X.conv Y).H ≤ Real.log (len A) + ((a*n:ℕ):ℝ) * Real.log 2 := by
  have hp := Cube.len_pos ha
  have h₁ := Cube.len_pos (show (A+A).Nonempty from by
    obtain ⟨x,hx⟩ := ha
    exact ⟨x+x,add_mem_add hx hx⟩)
  apply ((hx.conv hy).bound.trans (Real.log_le_log h₁ h)).trans_eq
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,add_comm]

lemma self_bound (P : Law G) : P.rd P ≤ 2*((P.conv P).H-P.H) := by
  have h := P.rd_triangle P.opp P
  rw [Law.rd_swap P.opp P] at h
  have e : P.rd P.opp = (P.conv P).H - P.H := by
    rw [Law.rd,Law.dif,Law.opp_opp,Law.H_opp]
    ring
  rw [e] at h
  linarith

lemma Minimal.start (h : Minimal A X Y)
    (ha : A.Nonempty) (hd : len (A+A) ≤ (2:ℝ)^(a*n)*len A) :
    1000 * X.rd Y ≤ 2000 * ((a*n:ℕ):ℝ) * Real.log 2 ∧
    Real.log (len A) - X.H ≤ 2000 * ((a*n:ℕ):ℝ) * Real.log 2 := by
  have hu := uniform_on ha
  have h₀ := h.2.2 _ _ hu hu
  have h₁ := self_bound (uniform A ha)
  have h₂ := On.sum_H ha hd hu hu
  simp only [score,uniform_H] at h₀ h₁
  constructor <;> linarith only [h₀,h₁,h₂,h.1.bound,h.2.1.bound,X.rd_nonneg Y]

lemma copies_cost (X : Law G) (n : ℕ) :
    (n:ℝ) * (copies X n).cost X ≤ (copies X (n+1)).H - X.H := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,copies_one,sub_self]
  | succ n ih =>
    have hd := (copies X n).diminish X X
    change (copies X (n+1)).cost X ≤ (copies X n).cost X at hd
    have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have he : (copies X (n+1)).cost X = (copies X (n+1+1)).H - (copies X (n+1)).H := rfl
    rw [Nat.cast_succ]
    linarith only [hm,he,ih]

lemma copies_plus (X P : Law G) (hn : 1 ≤ n) :
    ((copies X n).conv P).H ≤ (X.conv P).H + ((copies X n).H - X.H) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := X.diminish (copies X j) P
  rw [copies_add,copies_one]
  unfold Law.cost at h
  linarith

lemma Minimal.upper (h : Minimal A X Y) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n)*len A) {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 16^k) :
    (copies X t).H - X.H ≤ (2:ℝ)^k * (2000 * ((a*n:ℕ):ℝ) * Real.log 2) :=
  (gap_le X Y ht).trans ((budget_mono X Y ht').trans ((h.dyadic k).trans
    (mul_le_mul_of_nonneg_left (h.start ha hd).1 (by positivity))))

def translate (P : Law G) (x : G) := P.map (fun y => x+y)

lemma translate_bind (X P : Law G) : X.bind (translate P) = X.conv P := by
  apply Law.avg_ext
  intro f
  simp only [Law.avg_bind,translate,Law.avg_map,Law.avg_conv]

lemma translate_IC (X P : Law G) : X.IC (translate P) = P.cost X := by
  have h (x : G) : (translate P x).H = P.H :=
    Law.H_map_inj _ _ (fun _ _ e => add_left_cancel e)
  rw [Law.IC,translate_bind,Law.conv_comm]
  simp only [h,Law.avg_const,Law.cost]

lemma selected (X P : Law G) (h : 2*P.cost X ≤ (1/512:ℝ)^2) :
    ∃ R : G → Prop, 1/2 ≤ X.probability R ∧ (∀ x, R x → 0 < X.mass x) ∧
      ∀ x y, R x → R y →
      ∑ z, |(translate P x).mass z - (translate P y).mass z| ≤ (1:ℝ)/64 := by
  rw [← translate_IC] at h
  obtain ⟨R,hR,hs,hc⟩ := Law.selected_inputs X (translate P) _ (by norm_num) h
  refine ⟨R,hR,hs,?_⟩
  intro x y hx hy
  let U := translate P x
  let V := translate P y
  let T := fun z => V.mass z ≤ U.mass z
  have e : (∑ z, |U.mass z - V.mass z|) = 2*(U.probability T - V.probability T) := by
    calc
      _ = ∑ z, (2*((U.mass z * (if T z then (1:ℝ) else 0)) -
          V.mass z * (if T z then (1:ℝ) else 0)) - U.mass z + V.mass z) := by
        apply sum_congr rfl
        intro z _
        unfold T
        split
        next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
        next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,U.total,V.total]
        unfold Law.probability Law.avg
        ring
  have hg : U.probability T ≤ V.probability T + 4*(1/512:ℝ) := hc x y hx hy T
  change ∑ z, |U.mass z - V.mass z| ≤ _
  rw [e]
  linarith

#print axioms selected
#print axioms Minimal.upper

end Cyclic.U3Network
end
