import OrdersCoefficientsNearFourRefine

/-! Refine each metric difference code by a discrepancy from one
representative. Collisions then give exact additive quadruples. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Counting
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I G Y H : Type} [AddCommGroup G] [AddCommGroup H]
variable {p N : ℕ} [NeZero p] [Nonempty I]

lemma refine_key (u : I → H) (g : I → G) (φ : I × I → Y) (U : Finset G)
    (hh : ∀ a b c d, φ (a,b) = φ (c,d) → u a-u b = u c-u d)
    (hv : ∀ a b c d, φ (a,b) = φ (c,d) → g a-g b-(g c-g d) ∈ U) :
    ∃ f : I × I → Y × ↥U, ∀ a b c d, f (a,b) = f (c,d) →
      u a-u b = u c-u d ∧ g a-g b = g c-g d := by
  let e := Function.invFun φ
  let v := fun i => g (e i).1 - g (e i).2
  have h (a b : I) : g a-g b-v (φ (a,b)) ∈ U :=
    hv _ _ _ _ (Function.invFun_eq ⟨(a,b),rfl⟩).symm
  refine ⟨fun z => (φ z,⟨_,h z.1 z.2⟩),?_⟩
  intro a b c d he
  have hφ : φ (a,b) = φ (c,d) := congrArg Prod.fst he
  have h' : g a - g b - v (φ (a,b)) = g c - g d - v (φ (c,d)) :=
    congrArg (fun z => z.2.val) he
  rw [hφ,sub_left_inj] at h'
  exact ⟨hh _ _ _ _ hφ,h'⟩

variable [Fintype I] [Fintype Y]

omit [Nonempty I] [Fintype Y] in
lemma collide_count (u : I → ZMod p) (hi : Function.Injective u) (g : ZMod p → G)
    (f : I × I → Y)
    (h : ∀ a b c d, f (a,b) = f (c,d) →
      u a-u b = u c-u d ∧ g (u a)-g (u b) = g (u c)-g (u d)) :
    num (fun z : (I × I) × I × I => f z.1 = f z.2) ≤
      num (Quadruples (fun x => x ∈ Set.range u) g) := by
  apply num_inj (fun z => (u z.1.1,u z.2.2,u z.1.2))
  · rintro ⟨⟨a,b⟩,c,d⟩ he
    obtain ⟨hu,hg⟩ := h a b c d he
    have hc : u a+u d-u b = u c := by rw [add_sub_right_comm,hu,sub_add_cancel]
    change _ ∧ _ ∧ _ ∧ u a+u d-u b ∈ Set.range u ∧
      g (u a) + g (u d) = g (u b) + g (u a+u d-u b)
    rw [hc,add_comm (g (u b))]
    exact ⟨⟨a,rfl⟩,⟨d,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,sub_eq_sub_iff_add_eq_add.mp hg⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨w,x⟩,y,z⟩ ha hb he
    obtain ⟨rfl,rfl,rfl⟩ := (show a=w ∧ d=z ∧ b=x by simpa only
      [Prod.mk.injEq,hi.eq_iff] using he)
    have h1 := (h _ _ _ _ ha).1
    have h2 := (h _ _ _ _ hb).1
    congr 2
    exact hi (sub_left_inj.mp (h1.symm.trans h2))

lemma collision_rate {Z : Type} [Fintype Z] {P : ZMod p × ZMod p × ZMod p → Prop}
    (f : I × I → Z) (h : num (fun z : (I × I) × I × I => f z.1 = f z.2) ≤ num P)
    (hz : Fintype.card Z ≤ 2^N*Fintype.card I)
    (hp : Fintype.card (ZMod p) ≤ 2^N*Fintype.card I) :
    eps (4*N) ≤ Cube.pr P := by
  have hs : size Z ≤ 2^N*size I := by unfold size; exact_mod_cast hz
  have hs' : size (ZMod p) ≤ 2^N*size I := by unfold size; exact_mod_cast hp
  have he := (collision_values f).trans
    (mul_le_mul hs h (num_nonneg _) (by have := size_pos I; positivity))
  rw [size_prod] at he
  have h3 : size I ^ 3 ≤ (2:ℝ)^N * num P := by
    apply le_of_mul_le_mul_left _ (size_pos I)
    linarith only [he]
  rw [Cube.le_pr,eps,one_div,inv_mul_eq_div,size_prod,size_prod,← pow_two,← pow_succ',
    div_le_iff₀ (by positivity)]
  apply (pow_le_pow_left₀ (size_nonneg _) hs' _).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((2:ℝ)^N)^3)).trans_eq
  rw [Nat.mul_comm 4 N,pow_mul]
  ring

theorem from_key (u : I → ZMod p) (hi : Function.Injective u) (g : I → G)
    (f : I × I → Y)
    (h : ∀ a b c d, f (a,b) = f (c,d) → u a-u b = u c-u d ∧ g a-g b = g c-g d)
    (hy : Fintype.card Y ≤ 2^N*Fintype.card I)
    (hp : Fintype.card (ZMod p) ≤ 2^N*Fintype.card I) :
    ∃ F : ZMod p → G, (∀ i, F (u i) = g i) ∧
      eps (4*N) ≤ Cube.pr (Quadruples (fun x => x ∈ Set.range u) F) := by
  let F := Function.extend u g 0
  have he (i) : F (u i) = g i := hi.extend_apply _ _ _
  refine ⟨F,he,collision_rate f (collide_count u hi F f ?_) hy hp⟩
  intro a b c d h'
  simp only [he]
  exact h a b c d h'

#print axioms from_key
end Cyclic.Orders.NearFour.Metric
end
