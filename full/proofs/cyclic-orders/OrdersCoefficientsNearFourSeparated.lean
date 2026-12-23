import OrdersCoefficientsNearFourCount
import OrdersCoefficientsNearFourSeparateDefs
import OrdersDropNearFourDual

/-! Approximate additive quadruples in the mixed group give an exact
graph on a popular set. Norm estimates enter only through the covering
of differences, the dual grid and one final rounding operation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module Counting
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [AddCommGroup G] {p n : ℕ} [NeZero p]

lemma prepare (π : E →+ G) (S : ZMod p → Prop) (f : ZMod p → G) (hn : 1 ≤ n)
    (h : eps n ≤ Cube.pr (Good π S f)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I)
      (a : I → ZMod p) (φ : I × I → J),
      Function.Injective a ∧ (∀ i, S (a i)) ∧
      Fintype.card (ZMod p) ≤ 2^(40*n)*Fintype.card I ∧
      Fintype.card J ≤ 2^(40*n)*Fintype.card I ∧
      (metric π p).precise (fun i => (a i,f (a i))) φ 1 := by
  have hq : eps n * size (ZMod p)^3 ≤ num ((balls π).inQuad S f) := by
    rw [Cube.le_pr,size_prod,size_prod,← pow_two,← pow_succ'] at h
    refine h.trans (num_inj (fun z => ((z.1,z.2.2),(z.1+z.2.1-z.2.2,z.2.1))) ?_ ?_)
    · rintro ⟨a,u,v⟩ ⟨⟨ha,hu,hv,hw⟩,he⟩
      refine ⟨ha,hv,hw,hu,by dsimp;abel,?_⟩
      change Close π ((1:ℕ):ℝ) ((f a-f v)-(f (a+u-v)-f u))
      rw [Nat.cast_one,show f a-f v-(f (a+u-v)-f u) = Slope.alt4 f (a,u,v) by
        simp only [Slope.alt4]; abel]
      exact he
    · rintro ⟨a,u,v⟩ ⟨b,x,y⟩ _ _ he
      simp only [Prod.mk.injEq] at he
      rw [he.1.1,he.1.2,he.2.2]
  obtain ⟨I,J,hI,hJ,hne,a,φ,hi,hs,hp,hα,hφ⟩ := Ordered.Graph.prepare _ S f hn hq
  refine ⟨I,J,hI,hJ,hne,a,φ,hi,hs,?_,?_,?_⟩
  · rw [eps,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm,size,size] at hp
    have he : Fintype.card (ZMod p) ≤ 2^(5*n)*Fintype.card I := by exact_mod_cast hp
    exact he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · unfold size at hα
    exact_mod_cast hα
  · change ((balls π).graph (ZMod p)).precise _ φ (16*1)
    rw [mul_one]; exact hφ

omit [AddCommGroup G] in
lemma both_count {I J α : Type} [Fintype I] [Fintype J] [Fintype α] {U : Finset G}
    {a b : ℕ} (hi : Fintype.card I ≤ 2^b*Fintype.card J)
    (hu : U.card ≤ 2^b) (hα : Fintype.card α ≤ 2^a*Fintype.card I)
    (hp : Fintype.card (ZMod p) ≤ 2^a*Fintype.card I) :
    Fintype.card (α × ↥U) ≤ 2^(a+b+b)*Fintype.card J ∧
    Fintype.card (ZMod p) ≤ 2^(a+b+b)*Fintype.card J := by
  have h : 2^a*Fintype.card I ≤ 2^(a+b)*Fintype.card J := by
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  constructor
  · rw [Fintype.card_prod,Fintype.card_coe,pow_add 2 (a+b),mul_right_comm]
    exact Nat.mul_le_mul (hα.trans h) hu
  · exact (hp.trans h).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) (Nat.le_add_right _ _)))

theorem separated : Separated := by
  intro A ha
  let a := 40*A
  have ha' : 1 ≤ a := by unfold a; omega
  obtain ⟨c,hc,hpatch⟩ := patch transference a ha'
  obtain ⟨b,hb,hgraph⟩ := refine_graph a c ha' hc
  let C := 4*(a+b+b)+c
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn p _ G E _ _ _ _ hd π hfar S f h
  obtain ⟨I,α,hI,hα,hne,w,φ,hi,hs,hp,hφ,hx⟩ := prepare π S f (Nat.mul_pos ha (by omega)) h
  rw [← Nat.mul_assoc] at hp hφ
  let X := fun i => (w i,f (w i))
  have hπ : Far π ((2:ℝ)^(c*n)) := fun z hz hnorm => hfar z hz (hnorm.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
  have hd' := hd.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n
    (show A ≤ a by unfold a;omega)))
  obtain ⟨P⟩ := hpatch n hn hd' π hπ X hi φ hx hφ hp
  have hπ' : Far π 1 := fun z hz hnorm =>
    hπ z hz (hnorm.trans (one_le_pow₀ (by norm_num)))
  obtain ⟨J,hJ,hne',u,g,T,hu,hsize,ht,hg,hT⟩ := hgraph n hn π hπ' X hi φ hx hφ hp P
  let U := w ∘ u
  let ψ := fun z : J × J => φ (u z.1,u z.2)
  have hh (i j k l) (he : ψ (i,j) = ψ (k,l)) : U i-U j = U k-U l :=
    (classes hx he).1
  obtain ⟨key,hkey⟩ := refine_key U g ψ T hh hT
  obtain ⟨hkeysize,hpsz⟩ := both_count hsize ht hφ hp
  obtain ⟨F,hF,hquad⟩ := from_key U (hi.comp hu) g key hkey hkeysize hpsz
  refine ⟨fun x => x ∈ Set.range U,F,?_,(eps_le ?_).trans hquad,?_⟩
  · rintro _ ⟨i,rfl⟩; exact hs _
  · unfold C a
    simp only [add_mul,mul_assoc]
    omega
  · rintro _ ⟨i,rfl⟩
    rw [hF]
    exact (hg i).mono (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (by unfold C; omega : b ≤ C)))

#print axioms separated
end Cyclic.Orders.NearFour.Metric
end
