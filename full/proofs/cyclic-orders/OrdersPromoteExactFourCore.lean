import OrdersPromoteExactFourDefs

/-! Repeated sumsets and covers by arbitrary translates. The centres
are finite, but no finiteness is assumed for the error sets. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] {A B V W : Set G} {m n J K : ℕ}

@[simp] lemma sums_zero (V : Set G) : sums 0 V = 0 := zero_smul _ _
@[simp] lemma sums_one (V : Set G) : sums 1 V = V := one_smul _ _
lemma sums_add (m n : ℕ) (V : Set G) : sums (m+n) V = sums m V + sums n V :=
  add_smul _ _ _
lemma sums_mul (m n : ℕ) (V : Set G) : sums (m*n) V = sums m (sums n V) :=
  mul_smul _ _ _
lemma sums_pair (n : ℕ) (A B : Set G) : sums n (A+B) = sums n A + sums n B :=
  nsmul_add _ _ _
lemma sums_mono (h : A ⊆ B) (n : ℕ) : sums n A ⊆ sums n B :=
  Set.nsmul_subset_nsmul_left h
lemma sums_order (h : 0 ∈ V) (hle : m ≤ n) : sums m V ⊆ sums n V :=
  Set.nsmul_subset_nsmul (Set.Subset.rfl) h hle
lemma sums_single (h : 0 ∈ V) (hn : 1 ≤ n) : V ⊆ sums n V := by
  simpa only [sums_one] using sums_order h hn
lemma sums_point {x : G} (hx : x ∈ V) (n : ℕ) : n • x ∈ sums n V :=
  Set.nsmul_mem_nsmul hx
lemma sums_null (h : 0 ∈ V) (n : ℕ) : 0 ∈ sums n V := by simpa using sums_point h n
lemma sums_join {x y : G} (hx : x ∈ sums n V) (hy : y ∈ sums m V) :
    x+y ∈ sums (n+m) V := by rw [sums_add];exact Set.add_mem_add hx hy

lemma SymmZero.pair (ha : SymmZero A) (hb : SymmZero B) : SymmZero (A+B) := by
  refine ⟨by simpa using Set.add_mem_add ha.1 hb.1,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [neg_add]
  exact Set.add_mem_add (ha.2 _ hx) (hb.2 _ hy)

lemma SymmZero.iter (ha : SymmZero A) (n : ℕ) : SymmZero (sums n A) := by
  induction n with
  | zero => simp [SymmZero]
  | succ n ih => rw [sums_add,sums_one];exact ih.pair ha

lemma SymmZero.sub (ha : SymmZero A) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    x-y ∈ sums 2 A := by
  rw [show (2:ℕ)=1+1 by rfl,sums_add,sums_one,sub_eq_add_neg]
  exact Set.add_mem_add hx (ha.2 _ hy)

lemma deltas_symm (f : I → G) {P : Finset I} (hp : P.Nonempty) :
    SymmZero (deltas f P) := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨⟨x,hx,x,hx,sub_self _⟩,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact ⟨b,hb,a,ha,(neg_sub _ _).symm⟩

lemma deltas_finite (f : I → G) (P : Finset I) : (deltas f P).Finite := by
  refine ((P ×ˢ P).finite_toSet.image (fun z => f z.1-f z.2)).subset ?_
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma sums_finite (ha : A.Finite) (n : ℕ) : (sums n A).Finite := by
  induction n with
  | zero => rw [sums_zero]; exact Set.finite_singleton _
  | succ n ih => rw [sums_add,sums_one]; exact ih.add ha

lemma sums_mem {ι : Type} (U : Finset ι) (f : ι → G) (h : ∀ i ∈ U, f i ∈ A) :
    ∑ i ∈ U, f i ∈ sums U.card A := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi,sums_add,sums_one,sum_insert hi,add_comm (f i)]
    exact Set.add_mem_add (ih (fun j hj => h j (mem_insert_of_mem hj))) (h _ (mem_insert_self _ _))

lemma sums_iff (x : G) :
    x ∈ sums n A ↔ ∃ f : Fin n → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  refine ⟨?_,?_⟩
  · induction n generalizing x with
    | zero =>
      intro hx
      have hx' : x = 0 := hx
      exact ⟨0,fun i => i.elim0,by simp [hx']⟩
    | succ n ih =>
      rw [sums_add,sums_one,add_comm (sums n A)]
      rintro ⟨y,hy,z,hz,rfl⟩
      obtain ⟨f,hf,rfl⟩ := ih z hz
      refine ⟨Fin.cons y f,?_,by simp [Fin.sum_univ_succ]⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => simpa using hf i
  rintro ⟨f,hf,rfl⟩
  simpa using sums_mem univ f (fun i _ => hf i)

namespace HalvingCover

lemma mono (h : HalvingCover A V J) (ha : B ⊆ A) (hv : V ⊆ W) (hj : J ≤ K) :
    HalvingCover B W K := by
  obtain ⟨U,hs,hu⟩ := h
  refine ⟨U,hs.trans (Nat.pow_le_pow_right (by decide) hj),fun x hx => ?_⟩
  obtain ⟨u,hu',he⟩ := hu _ (ha hx)
  exact ⟨u,hu',hv he⟩

lemma single (h : A ⊆ V) : HalvingCover A V J :=
  ⟨{0},by simp [Nat.one_le_two_pow],fun x hx => ⟨0,mem_singleton_self _,by rw [sub_zero]; exact h hx⟩⟩

lemma add (h : HalvingCover A V J) (h' : HalvingCover B W K) : HalvingCover (A+B) (V+W) (J+K) := by
  obtain ⟨U,hU,ha⟩ := h
  obtain ⟨T,hT,hb⟩ := h'
  refine ⟨U+T,card_add_le.trans ((Nat.mul_le_mul hU hT).trans_eq (pow_add _ _ _).symm),?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,he⟩ := ha x hx
  obtain ⟨v,hv,hf⟩ := hb y hy
  exact ⟨u+v,Finset.add_mem_add hu hv,by rw [add_sub_add_comm]; exact Set.add_mem_add he hf⟩

lemma trans (h : HalvingCover A V J) (h' : HalvingCover V W K) : HalvingCover A W (J+K) := by
  obtain ⟨U,hU,ha⟩ := h
  obtain ⟨T,hT,hb⟩ := h'
  refine ⟨U+T,card_add_le.trans ((Nat.mul_le_mul hU hT).trans_eq (pow_add _ _ _).symm),?_⟩
  intro x hx
  obtain ⟨u,hu,he⟩ := ha x hx
  obtain ⟨v,hv,hf⟩ := hb _ he
  exact ⟨u+v,Finset.add_mem_add hu hv,by rw [← sub_sub]; exact hf⟩

end HalvingCover

#print axioms sums_iff
#print axioms HalvingCover.trans
end Cyclic.Orders.NearFour.Exact
end
