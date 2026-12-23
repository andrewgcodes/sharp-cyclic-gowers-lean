import NetworkDilationChain

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

open Cube (delta plane defect)
variable {K : ℕ}

def row (q : H → V) (x y : H) := q (x+y) - q x - q y

omit [Fintype H] in
lemma row_sym (q : H → V) (x y : H) : row q x y = row q y x := by
  unfold row
  rw [add_comm x y]
  abel

omit [Fintype H] in
lemma row_defect (q : H → V) (x y z : H) :
    defect (row q x) y z = delta q (0,x,y,z) - q 0 := by
  rw [Cube.delta_planes]
  simp only [defect,row,plane,zero_add,add_assoc]
  abel

def rowAlphabet (q : H → V) := (values (delta q)).image (fun v => v - q 0)

lemma row_defect_mem (q : H → V) (x y z : H) :
    defect (row q x) y z ∈ rowAlphabet q := by
  rw [row_defect]
  exact mem_image_of_mem (fun v => v - q 0) (Cube.value_mem _ _)

lemma col_defect_mem (q : H → V) (x y z : H) :
    defect (fun a => row q a x) y z ∈ rowAlphabet q := by
  rw [show (fun a => row q a x) = row q x from funext (fun _ => row_sym _ _ _)]
  exact row_defect_mem _ _ _ _

lemma row_card (q : H → V) (h : cnt (delta q) ≤ K) : (rowAlphabet q).card ≤ K :=
  card_image_le.trans h

def diagonal (q : H → V) (x : H) := (2:ℕ) • q x - row q x x

omit [Fintype H] in
lemma diagonal_defect (q : H → V) (x y : H) :
    defect (diagonal q) x y =
      -(defect (row q x) x y + defect (row q y) x y + defect (row q (x+y)) x y) := by
  simp only [defect,diagonal,two_smul]
  rw [row_sym q (x+y) x,row_sym q (x+y) y,row_sym q y x]
  unfold row
  abel

lemma diagonal_count (q : H → V) (h : cnt (delta q) ≤ K) :
    (defects (diagonal q)).card ≤ K^3 := by
  let S := rowAlphabet q
  have hs := row_card _ h
  have he : defects (diagonal q) ⊆ (S+S+S).image Neg.neg := by
    intro v hv
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
    rw [diagonal_defect]
    exact mem_image_of_mem _ (add_mem_add (add_mem_add (row_defect_mem _ _ _ _)
      (row_defect_mem _ _ _ _)) (row_defect_mem _ _ _ _))
  rw [pow_succ,sq]
  exact (card_le_card he).trans (card_image_le.trans
    (card_add_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul hs hs)) hs)))

def C (m : ℕ) (q : H → V) (x : H × H) := dil m (row q x.1) x.2

lemma C_count (q : H → V) (h : cnt (delta q) ≤ K) (hk : 0 < K) (j : ℕ) :
    cnt (C (2^j) q) ≤ K^(2*j) :=
  chain (fun t : H × H => row q t.1) Prod.snd
    (fun t => row_defect_mem q t.1) (row_card q h) hk (by positivity) le_rfl

lemma C_defects (q : H → V) (h : cnt (delta q) ≤ K) (x : H) (m : ℕ) :
    (defects (dil m (row q x))).card ≤ K*K := by
  let S := rowAlphabet q
  have hs := row_card _ h
  have he : defects (dil m (row q x)) ⊆ S.image (fun v => m • v) - S := by
    intro v hv
    obtain ⟨⟨y,z⟩,_,rfl⟩ := mem_image.mp hv
    have hh := sub_mem_sub (mem_image_of_mem (fun v => m • v) (row_defect_mem q x y z))
      (row_defect_mem q x (m • y) (m • z))
    have e : defect (dil m (row q x)) y z =
        m • defect (row q x) y z - defect (row q x) (m • y) (m • z) := by
      simp only [defect,dil,smul_add,smul_sub]
      abel
    change defect (dil m (row q x)) y z ∈ _
    rw [e]
    exact hh
  exact (card_le_card he).trans (card_sub_le.trans (Nat.mul_le_mul (card_image_le.trans hs) hs))

omit [Fintype H] in
lemma delta_hom (f : G →+ H) (q : H → V) (x a b c : G) :
    delta (q ∘ f) (x,a,b,c) = delta q (f x,f a,f b,f c) := by
  rw [Cube.delta_planes,Cube.delta_planes]
  simp only [plane,Function.comp_apply,map_add]

lemma delta_image [Fintype G] (q : H → V) (h : cnt (delta q) ≤ K) (f : G →+ H) :
    cnt (delta (q ∘ f)) ≤ K := by
  apply le_trans _ h
  apply card_values
  rintro ⟨x,a,b,c⟩
  rw [delta_hom]
  exact Cube.value_mem _ _

lemma delta_sub_count (f g : H → V) (hf : cnt (delta f) ≤ n) (hg : cnt (delta g) ≤ m) :
    cnt (delta (f-g)) ≤ n*m := by
  rw [show delta (f-g) = fun x => delta f x - delta g x from funext (Cube.delta_sub f g)]
  exact cnt_sub hf hg

lemma delta_row (q : H → V) (h : cnt (delta q) ≤ K) (f g : G →+ H) [Fintype G] :
    cnt (delta (fun x => row q (f x) (g x))) ≤ K*K*K :=
  delta_sub_count _ _ (delta_sub_count _ _ (delta_image q h (f+g)) (delta_image q h f))
    (delta_image q h g)

lemma delta_C (q : H → V) (h : cnt (delta q) ≤ K) (m : ℕ) :
    cnt (delta (C m q)) ≤ K^6 := by
  let f := AddMonoidHom.fst H H
  let g := AddMonoidHom.snd H H
  let u := fun x => row q (f x) (g x)
  let v := fun x => row q (f x) ((m • g) x)
  have hm : delta (m • u) = fun t => m • delta u t := by
    funext t
    simp only [delta,Cube.alt,Pi.smul_apply,smul_sub]
  have hu : cnt (delta (m • u)) ≤ K*K*K := by
    rw [hm]
    exact cnt_map (fun y => m • y) (delta_row q h f g)
  have he : C m q = m • u - v := by
    funext x
    simp only [C,dil,Pi.smul_apply,Pi.sub_apply,u,v,AddMonoidHom.smul_apply]
    rfl
  rw [he,show K^6 = K*K*K*(K*K*K) by ring]
  exact delta_sub_count _ _ hu (delta_row q h f (m • g))

#print axioms diagonal_count
#print axioms delta_C

end Cyclic.Network.Dilation
end
