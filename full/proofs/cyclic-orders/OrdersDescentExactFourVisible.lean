import OrdersDescentExactFourExtend

/-! A visible target can be predicted by translating a stable set
and guessing five joint defects. Only one translate and one color
are frozen within a chart. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Guard
open Finset Cube Counting
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m n k : ℕ} [NeZero p] {Z : ZMod p → Vec m} {E : Finset (ZMod p)}

lemma eps_sum (a b : ℕ) : eps (a+b) = eps a * eps b := by
  rw [eps,eps,eps,pow_add,one_div,one_div,one_div,mul_inv]

lemma hit_finite {I : Type} [Fintype I] [Nonempty I] (h : Fintype.card I ≤ 2^n)
    {Q : I → Prop} (hq : ∃ i, Q i) : eps n ≤ pr Q := by
  obtain ⟨i,hi⟩ := hq
  apply le_trans _ (pr_mono (P:=fun j => j=i) (fun _ h => h.symm ▸ hi))
  rw [pr_num,num_sum]
  simp only [sum_ite_eq',mem_univ,if_true,size]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

lemma select_fibre {I X : Type} [Fintype I] [Fintype X] [Nonempty I] [Nonempty X]
    (P : X → Prop) (Q : X → I → Prop)
    (hp : eps n ≤ pr P) (hq : ∀ x, P x → eps k ≤ pr (Q x)) :
    ∃ i, eps (n+k) ≤ pr (fun x => P x ∧ Q x i) := by
  have h := pr_partial P (fun x i => P x ∧ Q x i) (b:=eps k)
    (fun x hx => (hq x hx).trans (pr_mono fun i hi => ⟨hx,hi⟩))
  rw [pr_pair_rev (fun x i => P x ∧ Q x i)] at h
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => pr (fun x => P x ∧ Q x i)) univ_nonempty
  refine ⟨i,?_⟩
  rw [eps_sum]
  exact (mul_le_mul_of_nonneg_right hp (eps_pos k).le).trans
    (h.trans (Law.avg_of_le _ (fun i _ => hi i (mem_univ _))))

def pool (Z : ZMod p → Vec m) := insert (0 : Vec m) (values (defect Z))
abbrev Digit (Z : ZMod p → Vec m) := ↥(pool Z)
abbrev Tag (Z : ZMod p → Vec m) := Fin 5 → Digit Z
abbrev Index (Z : ZMod p → Vec m) := ZMod p × Tag Z

def null (Z : ZMod p → Vec m) : Digit Z := ⟨0,mem_insert_self _ _⟩

instance (Z : ZMod p → Vec m) : Inhabited (Digit Z) := ⟨null Z⟩

def atom (Z : ZMod p → Vec m) (x y : ZMod p) : Digit Z :=
  ⟨defect Z (x,y),mem_insert_of_mem (value_mem _ _)⟩

def proposed (E : Finset (ZMod p)) (i : Index Z) (x : ZMod p) (z : Vec m) : Prop :=
  i.1+x ∈ E ∧ z = Z (i.1+x) - Z i.1 + (i.2 0).val + (i.2 1).val - (i.2 2).val +
    (i.2 3).val - (i.2 4).val

def Eligible (Z : ZMod p → Vec m) (x : ZMod p) (z : Vec m) : Prop :=
  ∀ a, ∃ c : Tag Z, z = Z (a+x)-Z a + (c 0).val + (c 1).val - (c 2).val +
    (c 3).val - (c 4).val

lemma eligible_base (x) : Eligible Z x (Z x) := by
  intro a
  refine ⟨![atom Z a x,null Z,null Z,null Z,null Z],?_⟩
  simp [atom,null,defect]

lemma eligible_edge (s x) : Eligible Z x (edge Z s x) := by
  intro a
  refine ⟨![atom Z a x,null Z,atom Z s x,null Z,null Z],?_⟩
  simp [atom,null,defect,edge]
  abel

lemma eligible_one (x s h) : Eligible Z (x+h) (Z x + edge Z s h) := by
  intro a
  refine ⟨![atom Z a (x+h),atom Z x h,atom Z s h,null Z,null Z],?_⟩
  simp [atom,null,defect,edge]
  abel

lemma eligible_two (x s h t k) :
    Eligible Z (x+h+k) (Z x + edge Z s h + edge Z t k) := by
  intro a
  refine ⟨![atom Z a (x+h+k),atom Z x h,atom Z s h,atom Z (x+h) k,atom Z t k],?_⟩
  simp [atom,defect,edge]
  abel

lemma tag_size (hn : 1 ≤ n) (hz : Lifts n Z) : Fintype.card (Tag Z) ≤ 2^(10*n) := by
  have hl : Fintype.card (Digit Z) ≤ 2^(n+1) := by
    rw [Fintype.card_coe,pow_succ]
    exact (card_insert_le _ _).trans (by
      have ht := hz.regular (p:=p)
      unfold Regular at ht
      have hh : 0 < 2^n := by positivity
      omega)
  rw [Fintype.card_fun,Fintype.card_fin]
  refine (Nat.pow_le_pow_left hl _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma propose (hn : 1 ≤ n) (hz : Lifts n Z) (he : eps n ≤ pr (· ∈ E))
    {x z} (h : Eligible Z x z) : eps (11*n) ≤ pr (fun i : Index Z => proposed E i x z) := by
  have hp : eps n ≤ pr (fun a => a+x ∈ E) := by rwa [pr_shift (· ∈ E)]
  rw [show 11*n = n+10*n by omega,eps_sum]
  refine (mul_le_mul_of_nonneg_right hp (eps_pos _).le).trans
    (pr_partial _ (fun a c => proposed E (a,c) x z) ?_)
  intro a ha
  obtain ⟨v,hv⟩ := h a
  exact hit_finite (tag_size hn hz) ⟨v,ha,hv⟩

def Grid (E : Finset (ZMod p)) (Z : ZMod p → Vec m) (n : ℕ) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ v, Realizes Z (x-y) v → ‖v‖ ≤ eps n → Z x-Z y=v

lemma proposal_eq (hg : Grid E Z n) {i : Index Z} {x y a b}
    (hx : proposed E i x a) (hy : proposed E i y b) {v}
    (hi : Nil.integral (b-a-v)) (hh : ‖v‖ ≤ eps n) (hz : AffineLift Z) : b-a=v := by
  have he : b-a = Z (i.1+y)-Z (i.1+x) := by rw [hx.2,hy.2]; abel
  rw [he] at hi ⊢
  refine hg _ hy.1 _ hx.1 _ ?_ hh
  have hh' := iadd (hz ((i.1+y)-(i.1+x)) (i.1+x)) hi
  rw [sub_add_cancel] at hh'
  change Nil.integral (Z (i.1 + y - (i.1 + x)) - v)
  convert hh' using 1
  abel

#print axioms propose
#print axioms proposal_eq
end Cyclic.Orders.NearFour.Exact.Guard
end
