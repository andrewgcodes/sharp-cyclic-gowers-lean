import OrdersRectPrefix

/-! The algebra of one of the three rectangles. A kernel test on the
second label accounts for exactly five unary controls. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Ordered
open scoped Classical
set_option autoImplicit false

abbrev Five (Z : Type) := Z × Z × Z × Z × Z
abbrev Others (H : Type) := Pair H × Samples H

variable {H U Z V : Type} [AddCommGroup H] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] {m r n : ℕ}

def rest (C A B : H → U →ₗ[ℚ] Z) (b c a' b' : H) : U →ₗ[ℚ] Five Z :=
  (C a').prod ((A b).prod ((B c).prod ((A b').prod (B (b+c-b')))))

def axis (o : Tri H ≃ Tri H) (q : Samples H → Pair H)
    (C A B : H → U →ₗ[ℚ] Z) : Trial (Box H) H (Others H) U Z (Five Z) where
  e := (Equiv.prodCongr o (Equiv.refl (Samples H))).trans (Equiv.prodAssoc ..)
  left := C
  right := fun y => rest C A B y.1.1 y.1.2 (q y.2).1 (q y.2).2

omit [AddCommGroup H] in
def cheap (T : Tab m r H U) (n : ℕ) (C : H → U →ₗ[ℚ] Z) :=
  ∀ a, E m r n (fun p x z => C a (T p x z))

lemma axis_cheap (o : Tri H ≃ Tri H) (q : Samples H → Pair H)
    {T : Tab m r H U} {C A B : H → U →ₗ[ℚ] Z}
    (hC : cheap T n C) (hA : cheap T n A) (hB : cheap T n B) (x : Box H) :
    E m r (6*n) (fun p y z => (axis o q C A B).stack x (T p y z)) := by
  let t := o x.1
  let u := q x.2
  have h := (hC t.1).prod ((hC u.1).prod ((hA t.2.1).prod ((hB t.2.2).prod
    ((hA u.2).prod (hB (t.2.1 + t.2.2 - u.2))))))
  exact h.mono (by omega)

def aligned (P : Tri H → Prop) (M R : H → U →ₗ[ℚ] V) (W : H → Submodule ℚ V)
    (J : Tri H → U →ₗ[ℚ] V) (C A B : H → U →ₗ[ℚ] Z) :=
  ∀ a b c, P (a,b,c) → (C a).ker ≤ (J (a,b,c)).ker ∧
    ∀ v, v ∈ (A b).ker → v ∈ (B c).ker →
      ∀ L : V →ₗ[ℚ] V, W (a+b+c) ≤ L.ker → L (J (a,b,c) v) =
        L (M a v) + L (M b v) + L (M c v) - L (R (a+b+c) v)

def delta (J : Tri H → U →ₗ[ℚ] V) (t : Tri H) (w : H) (L : V →ₗ[ℚ] V) :=
  L.comp (J t - J (partner t w))

variable {P : Tri H → Prop} {M R : H → U →ₗ[ℚ] V} {W : H → Submodule ℚ V}
  {J : Tri H → U →ₗ[ℚ] V} {C A B : H → U →ₗ[ℚ] Z} {L : V →ₗ[ℚ] V}

lemma partner_kernels (ha : aligned P M R W J C A B) {a b c a' b' : H}
    (ht : corners P (a,b,c) (a',b')) (hL : W (a+b+c) ≤ L.ker) (hL' : W (a'+b+c) ≤ L.ker) :
    (C a).ker ≤ (delta J (a,b,c) b' L).ker ∧
    (rest C A B b c a' b').ker ≤ (delta J (a,b,c) b' L).ker := by
  obtain ⟨h₀,e₀⟩ := ha a b c ht.1
  obtain ⟨h₁,e₁⟩ := ha a b' (b+c-b') ht.2.1
  obtain ⟨h₂,e₂⟩ := ha a' b c ht.2.2.1
  obtain ⟨h₃,e₃⟩ := ha a' b' (b+c-b') ht.2.2.2
  constructor
  · intro v hv
    rw [LinearMap.mem_ker,delta,LinearMap.comp_apply,LinearMap.sub_apply,partner]
    simp only [LinearMap.mem_ker.mp (h₀ hv),LinearMap.mem_ker.mp (h₁ hv),sub_self,map_zero]
  intro v hv
  simp only [rest,LinearMap.ker_prod,Submodule.mem_inf] at hv
  obtain ⟨hv,hb,hc,hb',hc'⟩ := hv
  have hs (u : H) : u+b'+(b+c-b') = u+b+c := by abel
  rw [hs] at e₁ e₃
  have u₂ := e₂ v hb hc L hL'
  have u₃ := e₃ v hb' hc' L hL'
  rw [LinearMap.mem_ker.mp (h₂ hv),map_zero] at u₂
  rw [LinearMap.mem_ker.mp (h₃ hv),map_zero] at u₃
  have eq : L (M b v) + L (M c v) = L (M b' v) + L (M (b+c-b') v) := by
    rw [← add_right_inj (L (M a' v)),← add_assoc,← add_assoc]
    exact sub_left_inj.mp (u₂.symm.trans u₃)
  rw [LinearMap.mem_ker,delta,LinearMap.comp_apply,LinearMap.sub_apply,partner,map_sub]
  dsimp only
  rw [e₀ v hb hc L hL,e₁ v hb' hc' L hL,add_assoc,eq,← add_assoc,sub_self]

lemma partner_error {o : Tri H ≃ Tri H} {q : Samples H → Pair H}
    (ha : aligned P M R W J C A B) {x : Box H}
    (ht : corners P (o x.1) (q x.2))
    (hL : W ((o x.1).1+(o x.1).2.1+(o x.1).2.2) ≤ L.ker)
    (hL' : W ((q x.2).1+(o x.1).2.1+(o x.1).2.2) ≤ L.ker)
    {F : H → Row r H U} (hf : (axis o q C A B).Holds V n F x) :
    D r n (fun z y => delta J (o x.1) (q x.2).2 L (F y z)) := by
  have hh := partner_kernels (a := (o x.1).1) (b := (o x.1).2.1) (c := (o x.1).2.2)
    (a' := (q x.2).1) (b' := (q x.2).2) ha ht hL hL'
  exact hf _ hh.1 hh.2

#print axioms partner_error
end Cyclic.Orders.Rect
end
