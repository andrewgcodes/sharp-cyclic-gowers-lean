import OrdersReturnLines
import OrdersGowersJoin

/-! Rectangles in a graph of popular differences certify the line
hypothesis directly. This avoids any purification or cover step. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Completion

def squareParam (H : Type) [AddCommGroup H] :
    ((H × H) × H × H) ≃ (H × H × H) × H where
  toFun z := ((z.1.1-z.2.1,z.1.2-z.2.2,z.1.2-z.2.1),z.2.1)
  invFun z := ((z.1.1+z.2,z.1.2.2+z.2),z.2,z.1.2.2+z.2-z.1.2.1)
  left_inv := by rintro ⟨⟨a,b⟩,u,v⟩; simp
  right_inv := by rintro ⟨⟨a,b,c⟩,u⟩; simp

lemma rectangles (R : H → H → Prop) (Q : H × H × H → Prop)
    (h : eps n ≤ pr (fun z : H × H => R z.1 z.2))
    (he : ∀ a b u v, R a u → R b u → R a v → R b v → Q (a-u,b-v,b-u)) :
    eps (4*n) ≤ pr Q := by
  rw [le_pr,Counting.size_prod,← sq] at h
  have hc := Counting.four_cycles R _ (eps_pos _) h
  rw [Nat.mul_comm,eps_pow,← pr_pad Q H,← iso (squareParam H)]
  refine le_trans (b := pr (fun z : (H × H) × H × H =>
    (R z.1.1 z.2.1 ∧ R z.1.2 z.2.1) ∧ (R z.1.1 z.2.2 ∧ R z.1.2 z.2.2))) ?_
      (pr_mono fun _ hz => he _ _ _ _ hz.1.1 hz.1.2 hz.2.1 hz.2.2)
  rw [le_pr,Counting.size_prod,Counting.size_prod,← sq,← sq,← pow_mul]
  exact hc

omit [Module ℚ V] in
lemma rich_edges (P : H → Prop) (f : H → V)
    (E : H → H → Prop) (hd : ∀ t, P t → eps n ≤ pr (E t))
    (he : ∀ a b u v, P (a-u) → P (b-u) → P (a-v) → P (b-v) →
      E (a-u) u → E (b-u) u → E (a-v) v → E (b-v) v →
      f (a-u)+f (b-v) = f (b-u)+f (a-v)) :
    Rich n P f := by
  intro l hl S hs hp
  let R a u := S (a-u) ∧ E (a-u) u
  have hd' : eps (l+l) ≤ pr (fun z : H × H => R z.1 z.2) := by
    have h₀ : eps (l+l) ≤ pr (fun z : H × H => S z.1 ∧ E z.1 z.2) :=
      join S (fun t x => S t ∧ E t x) hp fun t ht =>
        ((eps_le hl).trans (hd t (hs t ht))).trans (pr_mono fun _ hx => ⟨ht,hx⟩)
    rw [pr_pair_rev R]
    rw [pr_pair_rev (fun t x => S t ∧ E t x)] at h₀
    apply h₀.trans_eq (Law.avg_congr _ ?_)
    intro u _
    exact (pr_shift_sub (fun t => S t ∧ E t u) u).symm
  rw [show 8*l = 4*(l+l) by omega]
  apply rectangles R _ hd'
  rintro a b u v ⟨h₁,e₁⟩ ⟨h₂,e₂⟩ ⟨h₃,e₃⟩ ⟨h₄,e₄⟩
  simp only [Quad,show a-u+(b-v)-(b-u)=a-v by abel]
  exact ⟨h₁,h₄,h₂,h₃,he _ _ _ _ (hs _ h₁) (hs _ h₂) (hs _ h₃) (hs _ h₄) e₁ e₂ e₃ e₄⟩

omit [Module ℚ V] in
lemma rich_derivative {P : H → Prop} {f : H → V} (g : H → V)
    (h : ∀ t, P t → eps n ≤ pr (fun x => f t = g x - g (x+t))) :
    Rich n P f := by
  apply rich_edges P f _ h
  intro a b u v _ _ _ _ ha hb hc hd
  simp only [add_sub_cancel] at ha hb hc hd
  rw [ha,hb,hc,hd]
  abel

def Separate (P : Steps s H → Prop) (f : Steps s H → V) : Prop :=
  ∀ i (e : H → Steps s H), Axis e i →
    ∀ a b c d, P (e a) → P (e b) → P (e c) → P (e d) → a+b=c+d →
      f (e a)+f (e b)=f (e c)+f (e d)

omit [Module ℚ V] in
theorem Separate.lines {P : Steps s H → Prop} {f : Steps s H → V}
    (h : Separate P f) (n : ℕ) : Lines n P f := by
  intro i e he
  apply rich_edges _ _ (fun _ _ => True)
  · intro t _
    rw [pr_true]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  · intro a b u v ha hb hc hd _ _ _ _
    exact h _ _ he _ _ _ _ ha hd hb hc (by abel)

omit [Module ℚ V] in
theorem face_lines {P : Steps s H → Prop} {f : Steps s H → V} (q : H → V)
    (h : ∀ t, P t → eps n ≤ pr (fun x => f t = face q univ t x)) :
    Lines n P f := by
  intro i e he
  let J := (univ : Word s).erase i
  apply rich_derivative (face q J (e 0))
  intro t ht
  apply (h (e t) ht).trans (pr_mono ?_)
  intro x hx
  have eq (y : H) : face q J (e t) y = face q J (e 0) y :=
    face_congr q (fun j hj => he.2 j (mem_erase.mp hj).1 t) y
  have hi := face_insert q (notMem_erase i univ) (e t) x
  rw [insert_erase (mem_univ i),he.1,eq,eq] at hi
  exact hx.trans hi

#print axioms Separate.lines
#print axioms face_lines
end Cyclic.Orders.Return
end
