import OrdersRectNearFourTags

/-! Two frozen palette labels describe the sum of a triple modulo a
small image. We use both tagged and untagged sums. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Drop (Trio total move)
open Cube (pr)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {p r n l e d u v m : ℕ} [NeZero p]
  {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
  (P : Palette u F) (D : Private v F) (S : FirstTest n l e d F Y)

abbrev Color (u : ℕ) := Labels u × Labels u
def color (x : Trio (ZMod p)) : Color u := (P.key x.1 x.2.1,P.key (x.1+x.2.1) x.2.2)

def chosen (i : Color u) (x : Trio (ZMod p)) :=
  (S.S x.1 ∧ S.S x.2.1 ∧ S.S x.2.2) ∧ color P x = i

lemma choose_color (hu : u ≤ n) : ∃ i, eps (5*n) ≤ pr (chosen P S i) := by
  let R := fun x : Trio (ZMod p) => S.S x.1 ∧ S.S x.2.1 ∧ S.S x.2.2
  have hR : eps (n+(n+n)) ≤ pr R := by
    rw [Drop.eadd,Drop.eadd,show pr R = pr S.S * pr (fun y : ZMod p × ZMod p =>
      S.S y.1 ∧ S.S y.2) from Drop.indep S.S (fun y : ZMod p × ZMod p => S.S y.1 ∧ S.S y.2),Drop.indep S.S S.S]
    exact mul_le_mul S.pop (mul_self_le_mul_self (Drop.epos n).le S.pop) (mul_nonneg (Drop.epos _).le (Drop.epos _).le)
      (Cube.pr_range _).1
  have hi : Fintype.card (Color u) ≤ 2^(u+u) := by
    simp [Color,Labels,pow_add]
  obtain ⟨i,h⟩ := Drop.freeze R (color P) hi hR
  exact ⟨i,(Drop.emono (by omega)).trans h⟩

def residual (a b : ZMod p) := F a + F b - F (a+b) - P.P (P.key a b)
def triple (F : ZMod p → ZMod p → ℝ) (x : Trio (ZMod p)) :=
  F x.1 + F x.2.1 + F x.2.2

def raw (a : ZMod p) (x : ZMod p) := D.U a (D.Z a x)

lemma decompose (x : Trio (ZMod p)) :
    triple F x = F (total x) + P.P (color P x).1 + P.P (color P x).2 +
      (residual P x.1 x.2.1 + residual P (x.1+x.2.1) x.2.2) := by
  unfold triple total color residual
  dsimp only
  abel

lemma triple_small {x y : Trio (ZMod p)} (hc : color P x = color P y)
    (he : total x = total y) : Small (4*u) (triple F x - triple F y) := by
  have ht (a b) : Small u (residual P a b) := P.small _ _
  rw [decompose P x,decompose P y,hc,he,add_sub_add_left_eq_sub]
  exact (((ht _ _).add (ht _ _)).sub ((ht _ _).add (ht _ _))).mono (by omega)

lemma raw_eq (a : ZMod p) : raw D a = F a - D.tag a := by
  funext x
  rw [Pi.sub_apply,D.formula,add_sub_cancel_right]
  rfl

lemma raw_triple (x : Trio (ZMod p)) : triple (raw D) x = triple F x - triple D.tag x := by
  unfold triple
  rw [raw_eq,raw_eq,raw_eq]
  abel

lemma raw_small {x y : Trio (ZMod p)} (hc : color P x = color P y)
    (he : total x = total y) (hu : u ≤ n) (hv : v ≤ n) :
    Small (10*n) (triple (raw D) x - triple (raw D) y) := by
  have ht (a) : Small v (D.tag a) := D.small a
  have hh (z) : Small (v+v+v) (triple D.tag z) := ((ht _).add (ht _)).add (ht _)
  rw [raw_triple,raw_triple,sub_sub_sub_comm]
  exact ((triple_small P hc he).sub ((hh x).sub (hh y))).mono (by omega)

lemma references (i : Color u) :
    ∃ ref : ZMod p → Trio (ZMod p), ∀ x, chosen P S i x →
      color P (ref (total x)) = color P x ∧ total (ref (total x)) = total x := by
  let ok (b : ZMod p) (x : Trio (ZMod p)) := chosen P S i x ∧ total x = b
  have hr (b : ZMod p) : ∃ r, (∃ x, ok b x) → ok b r := by
    by_cases h : ∃ x, ok b x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose ref h using hr
  refine ⟨ref,fun x hx => ?_⟩
  have ht := h (total x) ⟨x,hx,rfl⟩
  exact ⟨ht.1.2.trans hx.2.symm,ht.2⟩

def key (h : ZMod p × ZMod p) (x : Trio (ZMod p)) : Labels u × Labels u × Labels u :=
  (P.key x.1 h.1,P.key x.2.1 h.2,P.key x.2.2 (-(h.1+h.2)))

lemma freeze_keys {E : Trio (ZMod p) → Prop} (hE : eps n ≤ pr E)
    (s : Fin m → ZMod p × ZMod p) :
    ∃ x₀ : Trio (ZMod p), E x₀ ∧ eps (n+(u+(u+u))*m) ≤
      pr (fun x => E x ∧ ∀ i, key P (s i) x = key P (s i) x₀) := by
  let f (x : Trio (ZMod p)) := fun i => key P (s i) x
  have hi : Fintype.card (Fin m → Labels u × Labels u × Labels u) ≤ 2^((u+(u+u))*m) := by
    simp [Labels,pow_add,pow_mul]
  obtain ⟨y,hy⟩ := Drop.freeze E f hi hE
  obtain ⟨x₀,he,hx⟩ := Cube.pr_exists ((Drop.epos _).trans_le hy)
  exact ⟨x₀,he,hy.trans (Cube.pr_mono fun x h => ⟨h.1,fun i => congrFun (h.2.trans hx.symm) i⟩)⟩

#print axioms choose_color
#print axioms raw_small
#print axioms freeze_keys
end Cyclic.Orders.NearFour.Three
end
