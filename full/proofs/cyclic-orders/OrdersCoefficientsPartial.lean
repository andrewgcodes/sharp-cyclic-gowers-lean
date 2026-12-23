import OrdersCoefficients

/-! Partial return at the outer variable. The agreement set is kept
throughout, so every output column is an original entry or an input
box column. No cardinality bound on the set of whole rows is used. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered Denom.Exact
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {r n L K t d : ℕ} {B : Balls V} {P : Fin d → V}

lemma combined_mono (h : L ≤ K) (x : V) (hx : (combined B t L P).near n x) :
    (combined B t K P).near n x := by
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨y,?_,he⟩
  rcases hy with h|⟨s,hs,hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨s,hs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)),hb⟩

omit [Fintype H] in
lemma chain_enlarge {F : Row r H V} (h : L ≤ K) (hf : chain (combined B t L P) r n F) :
    chain (combined B t K P) r n F :=
  liftOK hf le_rfl id (fun _ _ => rfl) (fun _ _ => trivial) (combined_mono h)

namespace Partial

def size (L : ℕ) := extendCost*L + L*3
def budget (a b L : ℕ) := (size L)^a * 3 + (L^b) + ((size L)^a+(size L)^a+1+L^b+1)
def rate (a b : ℕ) := extendCost + a*extendCost + a*extendCost + b

lemma growth (a b : ℕ) : Growth (budget a b) := by
  have h := Growth.base
  have w : Growth (fun L => (size L)^a) :=
    (((Growth.const extendCost).mul h).add (h.mul (Growth.const 3))).pow a
  have g := h.pow b
  have u := Growth.const 1
  exact (((w.mul (Growth.const 3)).add g).add ((((w.add w).add u).add g).add u))

omit [AddCommGroup V] in
lemma symbols_all {X : Type} [Fintype X] {F : X → V} {A : Finset V}
    (h : ∀ x, F x ∈ A) : symbols (fun _ => True) F ≤ A.card := by
  unfold symbols
  apply card_le_card
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact h x

end Partial

def partialSource (S : H → Prop) (F : H → Row r H V) (P : Fin d → V) (x : V) :=
  (∃ a, S a ∧ ∃ z, F a z = x) ∨ ∃ i, P i = x

theorem partial_return (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L t d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (B : Balls V), Short.Lift.Stable B → ∀ (S : H → Prop) (F : H → Row r H V)
        (P : Fin d → V),
        symbols (fun z : H × (Fin r → H) => S z.1) (Function.uncurry F) ≤ 2^L →
        (∀ a, S a → chain (combined B t L P) r n (F a)) →
        eps n ≤ pr (quad (tag (combined B t L P) r n) S F) →
        ∃ (T : H → Prop) (j : ℕ) (U : Fin j → V), (∀ a, T a → S a) ∧
          eps (C*n) ≤ pr T ∧ j ≤ L^C ∧ (∀ i, partialSource S F P (U i)) ∧
          ∀ a, T a → ∃ g, D r (C*n) g ∧ ∀ z, Thick B (L^C*t) (RBox (L^C) U) (F a z - g z) := by
  obtain ⟨a,ha,h₁⟩ := chain_return (r+1)
  obtain ⟨b,hb,h₂⟩ := chain_return r
  obtain ⟨e,he⟩ := Partial.growth a b
  let C := Partial.rate a b + e + 1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L t d hn hl hd H V _ _ _ _ B hB S F P hsy hF hq
  let A := (univ.filter (fun z : H × (Fin r → H) => S z.1)).image (Function.uncurry F)
  have hmem (i) (hi : S i) (z) : F i z ∈ A :=
    mem_image.mpr ⟨(i,z),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  obtain ⟨G,hG,hg,hword⟩ := extend (by omega : 1 ≤ n) hF hq
  let J := Partial.size L
  have hext : 1 ≤ extendCost := by unfold extendCost; decide
  have hn' : n ≤ extendCost*n := Nat.le_mul_of_pos_left _ hext
  have hl' : extendCost*n ≤ J :=
    (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
  have hJ : L ≤ J := (Nat.le_mul_of_pos_left _ hext).trans (Nat.le_add_right _ _)
  have hmem' (p) : G p ∈ alphabet A 1 := by
    obtain ⟨u,v,w,hu,hv,hw,eq⟩ := hword (p 0)
    have hh := congrFun eq (Fin.tail p)
    simp only [slice,Fin.cons_self_tail,Pi.add_apply,Pi.sub_apply] at hh
    rw [hh]
    exact alphabet_step (hmem u hu _) (hmem v hv _) (hmem w hw _)
  have hsy' : symbols (fun _ => True) G ≤ 2^J := by
    apply (Partial.symbols_all hmem').trans ((alphabet_card A _).trans ?_)
    apply (Nat.pow_le_pow_left hsy _).trans
    rw [← pow_mul,pow_one]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  obtain ⟨j,Y,g,hj,hY,hD,hy⟩ := h₁ (hn.trans hn') hl' (hd.trans hJ) B hB G P hsy'
    (chain_enlarge hJ hG)
  have horig (v) (hv : v ∈ A) :
      ∃ p : H × (Fin r → H), S p.1 ∧ Function.uncurry F p = v := by
    obtain ⟨p,hp,hv⟩ := mem_image.mp hv
    exact ⟨p,(mem_filter.mp hp).2,hv⟩
  have hy' (i) : Y i ∈ alphabet A 1 ∨ ∃ j, P j = Y i := by
    rcases hY i with ⟨x,_,h⟩|h
    · rw [← h]; exact Or.inl (hmem' _)
    · exact Or.inr h
  obtain ⟨Z,hZ,hz⟩ := alphabet_provenance (S := fun p : H × (Fin r → H) => S p.1)
    (f := Function.uncurry F) horig hy'
  obtain ⟨M,hM⟩ := D_succ.mp hD
  choose k hk using hM
  obtain ⟨v,hv⟩ := Return.pigeon (fun u => S u ∧ slice G u = F u) k hg
  let T := fun u => (S u ∧ slice G u = F u) ∧ k u = v
  obtain ⟨u,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hv)
  have hs : symbols (fun _ => True) (F u) ≤ 2^L :=
    (Partial.symbols_all (hmem u hu.1.1)).trans hsy
  obtain ⟨j',X,g₀,hj',hX,hg₀,hx⟩ := h₂ hn hl hd B hB (F u) P hs (hF u hu.1.1)
  have hrate : extendCost*n + a*(extendCost*n) + a*(extendCost*n) + b*n ≤ C*n := by
    unfold C Partial.rate
    simp only [add_mul,mul_assoc]
    omega
  have hbits : J^a*3 + L^b + (J^a+J^a+1+L^b+1) ≤ L^C :=
    (he L (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  refine ⟨T,_,Fin.append (flatten Z) X,fun _ h => h.1.1,
    (eps_le (by omega)).trans hv,?_,?_,?_⟩
  · rw [pow_one]
    exact (Nat.add_le_add (Nat.mul_le_mul_right 3 hj) hj').trans (by omega)
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rcases hZ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 with ⟨p,hp,h⟩|h
      · exact Or.inl ⟨p.1,hp,p.2,h⟩
      · exact Or.inr h
    | right i =>
      rw [Fin.append_right]
      rcases hX i with ⟨z,_,h⟩|h
      · exact Or.inl ⟨u,hu.1.1,z,h⟩
      · exact Or.inr h
  · intro w hw
    have ht := ((hk w).sub (hk u)).add hg₀
    rw [hw.2,hu.2,sub_sub_sub_cancel_right] at ht
    refine ⟨_,ht.mono (by omega),fun z => ?_⟩
    have hlocal (p) (hp : T p) :
        Thick B (J^a*t) (RBox (J^a) (flatten Z)) (F p z - slice g p z) := by
      rw [← hp.1.2]
      exact (hy (Fin.cons p z)).mono le_rfl (fun _ h => signed_subst hz h)
    have hnear := thick_pair (thick_diff (hlocal w hw) (hlocal u hu)) (hx z)
    have hcost : J^a*t+J^a*t+L^b*t ≤ L^C*t := by
      rw [← add_mul,← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    convert hnear.mono hcost (fun _ h => h.mono (by omega : J^a+J^a+1+L^b+1 ≤ L^C)) using 1
    simp only [Pi.add_apply,Pi.sub_apply]
    abel

#check partial_return
#print axioms partial_return
end Cyclic.Orders.Coefficients
end
