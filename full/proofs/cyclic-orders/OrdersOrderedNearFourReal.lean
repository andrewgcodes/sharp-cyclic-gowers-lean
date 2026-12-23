import OrdersOrderedNearFourNatural
import OrdersOrderedNearFourEncode

noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3.Predict
open scoped Pointwise
variable [AddCommGroup V] [Module ℝ V]

theorem many_lifts (a : ℕ) : ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
      (A : Finset (ZMod p)) (q : ZMod p → V),
      (p:ℝ)/2^(a*n) ≤ len A →
      len (graph A q + graph A q) ≤ 2^(a*n) * len A →
      ∃ D ⊆ A, (p:ℝ)/2^(b*n) ≤ len D ∧ ∃ (d : ℕ) (Z : ZMod p → Vec d)
        (U : Vec d →ₗ[ℝ] V) (C : V), Lifts (b*n) Z ∧ ∀ x ∈ D, q x = C + U (Z x) := by
  obtain ⟨b,hb,h⟩ := nat_lifts a
  refine ⟨b,hb,?_⟩
  intro n hn p _ V _ _ A q ha hd
  obtain ⟨v,hv,he⟩ := encode (b*n) q
  have h' : len (graph A (fun x => (v x:ℤ)) + graph A (fun x => (v x:ℤ))) ≤ 2^(a*n)*len A := by
    apply le_trans _ hd
    apply U3.Lifts.sum_images
    intro x _ y _ z _ t _ e
    apply Prod.ext
    · exact (congrArg Prod.fst e : x+y = z+t)
    change (v x:ℤ)+v y = v z+v t
    exact_mod_cast hv x y z t (congrArg Prod.snd e)
  obtain ⟨D,hD,hm,d,Z,L,c,hZ,hq⟩ := h hn (Fact.out : Nat.Prime p) A v ha h'
  obtain ⟨T,k,hk⟩ := he D Z hZ L c hq
  exact ⟨D,hD,hm,d,Z,T,k,hZ,hk⟩

variable [NeZero p]
omit [Module ℝ V] in
theorem freiman_len {D : ZMod p → Prop} {q : ZMod p → V} (hf : Freiman D q) :
    let S := univ.filter D
    len (graph S q + graph S q) ≤ (p:ℝ) := by
  intro S
  have h : len (S.image id + S.image id) ≤ (p:ℝ) := by
    apply (Cube.len_card _).trans
    simp [Counting.size,ZMod.card]
  apply le_trans _ h
  apply U3.Lifts.sum_images
  exact fun x hx y hy z hz w hw e => Prod.ext e
    (hf x y z w (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2 (mem_filter.mp hw).2 e)

omit [Module ℝ V] in
theorem regular_len {q : ZMod p → V} (h : Regular n q) :
    len (graph univ q + graph univ q) ≤ (2:ℝ)^n * len (univ : Finset (ZMod p)) := by
  let g := fun z : V × ZMod p => (z.2, z.1 + q z.2)
  let T := Cube.values (defect q)
  have hh : graph univ q + graph univ q ⊆ (T ×ˢ univ).image g := by
    intro w hw
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(defect q (x,y),x+y),mem_product.mpr
      ⟨Cube.value_mem _ _,mem_univ _⟩,Prod.ext rfl (sub_add_cancel _ _)⟩
  refine ((Cube.len_mono hh).trans (Cube.len_image _ _)).trans ?_
  rw [Cube.len_prod]
  exact mul_le_mul_of_nonneg_right ((len_card_iff T).mpr h) (Cube.len_nonneg _)

omit [Module ℝ V] in
theorem regular_atom (hn : 1 ≤ n) {f : ZMod p → V} (hf : Regular n f)
    (c : V) (h : eps n ≤ pr (fun x => f x = c)) :
    (Cube.values f).card ≤ 2^(10*n) := by
  obtain ⟨P,hP⟩ := ordered_regular.mp hf
  have b : Ordered.Bounds (fun (_ : ℕ) (v : V) => v = 0) := by
    refine ⟨fun _ => rfl,fun hh _ => hh,?_,?_⟩
    · rintro _ _ _ _ rfl rfl;exact zero_add _
    · rintro _ _ _ _ rfl rfl;exact sub_zero _
  obtain ⟨Q,hQ⟩ := b.atomAt hn f P (by
    intro x y
    obtain ⟨i,hi⟩ := hP x y
    exact ⟨i,sub_eq_zero.mpr hi⟩) c (by simp only [sub_eq_zero];exact h)
  have he : Cube.values f ⊆ univ.image Q := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi⟩ := hQ x
    exact mem_image.mpr ⟨i,mem_univ _,(sub_eq_zero.mp hi).symm⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp [Ordered.Idx]))

end GraphLift

open GraphLift in
theorem graph_lifts : GraphLifts := by
  intro a _
  obtain ⟨b,hb,h⟩ := many_lifts a
  refine ⟨b,hb,?_⟩
  intro n hn p _ V _ _ D q hd hf
  let A := univ.filter D
  have hA : (p:ℝ)/2^(a*n) ≤ len A := by
    apply len_pr.mp
    simpa [A] using hd
  obtain ⟨S,hs,hm,d,Z,U,C,hz,hq⟩ := h n hn A q hA
    ((freiman_len hf).trans ((div_le_iff₀' (by positivity)).mp hA))
  exact ⟨(· ∈ S),fun _ hx => (mem_filter.mp (hs hx)).2,len_pr.mpr hm,d,Z,U,C,hz,hq⟩

open GraphLift in
theorem tagged_lifts : TaggedLifts := by
  intro a ha
  obtain ⟨b,hb,h⟩ := many_lifts a
  refine ⟨10*(a+b),by omega,?_⟩
  intro n hn p _ V _ _ q hq
  have hl : (p:ℝ)/2^(a*n) ≤ len (univ : Finset (ZMod p)) := by
    rw [len,card_univ,ZMod.card]
    exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  obtain ⟨S,_,hm,d,Z,U,C,hz,he⟩ := h n hn univ q hl (regular_len hq)
  let t := fun x => q x - U (Z x)
  have ht : Regular ((a+b)*n) t := by
    rw [add_mul]
    exact ordered_regular.mpr ((ordered_regular.mp hq).sub
      (ordered_regular.mp (hz.regular.map U.toAddMonoidHom)))
  have hp : eps ((a+b)*n) ≤ pr (fun x => t x = C) := by
    apply (eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left b a))).trans
    exact (len_pr.mpr hm).trans (Cube.pr_mono fun x hx => sub_eq_iff_eq_add.mpr (he x hx))
  have hsize : b*n ≤ 10*(a+b)*n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨d,Z,U,t,⟨hz.size.trans hsize,fun x i => (hz.bound x i).trans
    (pow_le_pow_right₀ (by norm_num) hsize),hz.character,?_⟩,?_,fun x => ?_⟩
  · intro _
    exact ordered_regular.mpr ((ordered_regular.mp hz.regular).mono hsize)
  · rw [mul_assoc]
    exact regular_atom (by exact Nat.mul_pos (by omega) (by omega)) ht C hp
  · unfold t
    abel

#check graph_lifts
#print axioms graph_lifts
#check tagged_lifts
#print axioms tagged_lifts
end Cyclic.Orders.NearFour
end
