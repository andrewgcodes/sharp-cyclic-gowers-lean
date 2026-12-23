import OrdersOrderedDefs
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

variable [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
theorem PrefixErr.zero {E : V → Prop} (he : E 0) :
    PrefixErr m l E (0 : Row m H V) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    refine ⟨fun _ => 0, fun _ => ⟨⟨0, by positivity⟩, ?_⟩⟩
    change PrefixErr m l E (0 - 0 : Row m H V)
    rwa [sub_zero]

theorem D.zero : D r l (0 : Row r H V) := PrefixErr.zero rfl

theorem BottomErr.zero : BottomErr r l (0 : H → Row r H V) := by
  refine ⟨fun _ => 0, fun _ => ⟨0, by positivity⟩, ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  exact D.zero

theorem E.zero : E m r l (0 : Tab m r H V) := PrefixErr.zero BottomErr.zero

def pairDecode (h : l+j ≤ n) : Idx n → Idx l × Idx j :=
  Function.invFun (Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) h) ∘
    (finCongr (pow_add 2 l j).symm) ∘ finProdFinEquiv)

theorem pair_surj (h : l+j ≤ n) : Function.Surjective (pairDecode h) := by
  apply Function.invFun_surjective
  exact (Fin.castLE_injective _).comp ((finCongr _).injective.comp finProdFinEquiv.injective)

def Joins (op : V → U → W) :=
  ∀ a b c d, op (a - b) (c - d) = op a c - op b d

theorem Joins.plus {op : V → U → W} (h : Joins op) (a b c d) :
    op (a+b) (c+d) = op a c + op b d := by
  have h' := h (a+b) b (c+d) d
  rw [add_sub_cancel_right,add_sub_cancel_right] at h'
  exact (eq_sub_iff_add_eq.mp h').symm

theorem Joins.pi {op : V → U → W} (h : Joins op) (ι : Type) :
    Joins (fun (f : ι → V) (g : ι → U) i => op (f i) (g i)) :=
  fun _ _ _ _ => funext fun _ => h _ _ _ _

theorem PrefixErr.combine {E : V → Prop} {E' : U → Prop} {E'' : W → Prop}
    {F : Row m H V} {G : Row m H U} (hf : PrefixErr m l E F) (hg : PrefixErr m j E' G)
    (h : l+j ≤ n) (op : V → U → W) (ho : Joins op)
    (he : ∀ a b, E a → E' b → E'' (op a b)) :
    PrefixErr m n E'' (fun p => op (F p) (G p)) := by
  induction m with
  | zero => exact he _ _ hf hg
  | succ m ih =>
    obtain ⟨P,hp⟩ := hf
    obtain ⟨Q,hq⟩ := hg
    refine ⟨fun i p => op (P (pairDecode h i).1 p) (Q (pairDecode h i).2 p), fun t => ?_⟩
    obtain ⟨i,hi⟩ := hp t
    obtain ⟨k,hk⟩ := hq t
    obtain ⟨a,ha⟩ := pair_surj h (i,k)
    refine ⟨a, ?_⟩
    simp only [ha]
    have hh := ih hi hk
    simp only [Pi.sub_apply, ho _ _ _ _] at hh
    exact hh

theorem D.combine {F : Row r H V} {G : Row r H U} (hf : D r l F) (hg : D r j G)
    (h : l+j ≤ n) (op : V → U → W) (ho : Joins op) :
    D r n (fun p => op (F p) (G p)) := by
  apply PrefixErr.combine hf hg h op ho
  rintro _ _ rfl rfl
  simpa only [sub_self] using ho 0 0 0 0

theorem BottomErr.combine {F : H → Row r H V} {G : H → Row r H U}
    (hf : BottomErr r l F) (hg : BottomErr r j G) (h : l+j ≤ n)
    (op : V → U → W) (ho : Joins op) :
    BottomErr r n (fun x z => op (F x z) (G x z)) := by
  obtain ⟨P,k,hp⟩ := hf
  obtain ⟨Q,s,hq⟩ := hg
  choose a ha using fun x => pair_surj h (k x,s x)
  refine ⟨fun i z => op (P (pairDecode h i).1 z) (Q (pairDecode h i).2 z), a, ?_⟩
  simpa only [ha, ho _ _ _ _] using hp.combine hq h _ (ho.pi H)

theorem E.combine {F : Tab m r H V} {G : Tab m r H U}
    (hf : E m r l F) (hg : E m r j G) (h : l+j ≤ n)
    (op : V → U → W) (ho : Joins op) :
    E m r n (fun p x z => op (F p x z) (G p x z)) :=
  PrefixErr.combine hf hg h _ ((ho.pi (Fin r → H)).pi H)
    (fun _ _ ha hb => BottomErr.combine ha hb h op ho)

variable [AddCommGroup H]

theorem PrefixOK.zero {R E : V → Prop} (hr : R 0) (he : E 0) :
    PrefixOK m l R E (0 : Row m H V) := by
  induction m with
  | zero => exact hr
  | succ m ih =>
    refine ⟨fun _ => ih, fun _ => 0, fun _ => ih, fun _ _ => ⟨⟨0, by positivity⟩, ?_⟩⟩
    change PrefixErr m l E (0+0-0-0 : Row m H V)
    simp only [add_zero,sub_zero]
    exact PrefixErr.zero he

theorem A.zero : A r l (0 : Row r H V) := PrefixOK.zero trivial rfl
theorem Regular.zero : Regular l (0 : H → V) := by
  exact ⟨fun _ => 0, fun _ _ => ⟨⟨0, by positivity⟩, by simp⟩⟩
theorem Bottom.zero : Bottom r l (0 : H → Row r H V) := ⟨Regular.zero,A.zero⟩
theorem B.zero : B m r l (0 : Tab m r H V) := PrefixOK.zero Bottom.zero BottomErr.zero

theorem PrefixOK.combine {R E : V → Prop} {R' E' : U → Prop} {R'' E'' : W → Prop}
    {F : Row m H V} {G : Row m H U} (hf : PrefixOK m l R E F) (hg : PrefixOK m j R' E' G)
    (h : l+j ≤ n) (op : V → U → W) (ho : Joins op)
    (hr : ∀ a b, R a → R' b → R'' (op a b))
    (he : ∀ a b, E a → E' b → E'' (op a b)) :
    PrefixOK m n R'' E'' (fun p => op (F p) (G p)) := by
  induction m with
  | zero => exact hr _ _ hf hg
  | succ m ih =>
    obtain ⟨hs,P,hP,hp⟩ := hf
    obtain ⟨ht,Q,hQ,hq⟩ := hg
    refine ⟨fun t => ih (hs t) (ht t),
      fun i p => op (P (pairDecode h i).1 p) (Q (pairDecode h i).2 p),
      fun _ => ih (hP _) (hQ _), fun t u => ?_⟩
    obtain ⟨i,hi⟩ := hp t u
    obtain ⟨k,hk⟩ := hq t u
    obtain ⟨a,ha⟩ := pair_surj h (i,k)
    refine ⟨a, ?_⟩
    simp only [ha]
    have hh :=
      hi.combine hk h op ho he
    simp only [Pi.sub_apply,Pi.add_apply,ho _ _ _ _,ho.plus] at hh
    exact hh

theorem A.combine {F : Row r H V} {G : Row r H U} (hf : A r l F) (hg : A r j G)
    (h : l+j ≤ n) (op : V → U → W) (ho : Joins op) :
    A r n (fun p => op (F p) (G p)) := by
  apply PrefixOK.combine hf hg h op ho (fun _ _ _ _ => trivial)
  rintro _ _ rfl rfl
  simpa only [sub_self] using ho 0 0 0 0

theorem Regular.combine {F : H → V} {G : H → U} (hf : Regular l F) (hg : Regular j G)
    (h : l+j ≤ n) (op : V → U → W) (ho : Joins op) :
    Regular n (fun x => op (F x) (G x)) := by
  obtain ⟨P,hp⟩ := hf
  obtain ⟨Q,hq⟩ := hg
  refine ⟨fun i => op (P (pairDecode h i).1) (Q (pairDecode h i).2), fun t u => ?_⟩
  obtain ⟨i,hi⟩ := hp t u
  obtain ⟨k,hk⟩ := hq t u
  obtain ⟨a,ha⟩ := pair_surj h (i,k)
  refine ⟨a, ?_⟩
  simp only [ha]
  rw [← ho.plus, ← ho, hi, hk]

theorem Bottom.combine {F : H → Row r H V} {G : H → Row r H U}
    (hf : Bottom r l F) (hg : Bottom r j G) (h : l+j ≤ n)
    (op : V → U → W) (ho : Joins op) :
    Bottom r n (fun x z => op (F x z) (G x z)) :=
  ⟨hf.1.combine hg.1 h _ (ho.pi _),hf.2.combine hg.2 h _ (ho.pi _)⟩

theorem B.combine {F : Tab m r H V} {G : Tab m r H U}
    (hf : B m r l F) (hg : B m r j G) (h : l+j ≤ n)
    (op : V → U → W) (ho : Joins op) :
    B m r n (fun p x z => op (F p x z) (G p x z)) :=
  PrefixOK.combine hf hg h _ ((ho.pi (Fin r → H)).pi H)
    (fun _ _ ha hb => Bottom.combine ha hb h op ho)
    (fun _ _ ha hb => BottomErr.combine ha hb h op ho)

end Cyclic.Orders.Ordered
end
