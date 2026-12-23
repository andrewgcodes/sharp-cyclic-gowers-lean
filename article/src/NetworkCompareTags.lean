import NetworkCompareDefs
import ShortBox

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

variable {W : Fin k → V} {f g : H → V} {K' : ℝ} {m : ℕ}

omit [AddCommGroup H] [AddCommGroup V] in
lemma image_pair (op : V → V → V) (hf : len (values f) ≤ K) (hg : len (values g) ≤ K') :
    len (values (fun x => op (f x) (g x))) ≤ K * K' :=
  (Common.factors (fun x => (f x,g x)) (Function.uncurry op)).trans (Common.pair_cost hf hg)

omit [AddCommGroup H] in
lemma Tagged.mono (hf : Tagged n K W f) (hm : n ≤ m) (hk : K ≤ K') :
    Tagged m K' W f := by
  obtain ⟨u,hu,h⟩ := hf
  exact ⟨u,hu.trans hk,fun x => Short.box_bits_mono (h x) hm⟩

omit [AddCommGroup H] in
lemma Tagged.add (hf : Tagged n K W f) (hg : Tagged n K' W g) (hn : 2 ≤ n) :
    Tagged (n^3) (K*K') W (f+g) := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  refine ⟨u+v,image_pair (·+·) hu hv,?_⟩
  intro x
  rw [Pi.add_apply,Pi.add_apply,show f x + g x - (u x+v x) = (f x-u x)+(g x-v x) by abel]
  exact Short.box_add_bits hn (h x) (h' x)

omit [AddCommGroup H] in
lemma Tagged.sub (hf : Tagged n K W f) (hg : Tagged n K' W g) (hn : 2 ≤ n) :
    Tagged (n^3) (K*K') W (f-g) := by
  obtain ⟨u,hu,h⟩ := hf
  obtain ⟨v,hv,h'⟩ := hg
  refine ⟨u-v,image_pair (·-·) hu hv,?_⟩
  intro x
  rw [Pi.sub_apply,Pi.sub_apply,show f x - g x - (u x-v x) = (f x-u x)-(g x-v x) by abel]
  exact Short.box_sub_bits hn (h x) (h' x)

omit [AddCommGroup H] in
lemma Tagged.sub_from (hf : Tagged n K W f) (hg : len (values g) ≤ K') :
    Tagged n (K*K') W (g-f) := by
  obtain ⟨u,hu,h⟩ := hf
  refine ⟨g-u,(image_pair (·-·) hg hu).trans_eq (mul_comm _ _),?_⟩
  intro x
  rw [Pi.sub_apply,Pi.sub_apply,show g x - f x - (g x-u x) = -(f x-u x) by abel]
  exact Short.box_neg (h x)

omit [AddCommGroup H] in
lemma Tagged.eq (hf : Tagged n K W f) (e : ∀ x, f x = g x) : Tagged n K W g :=
  funext e ▸ hf

variable {T : H → Vec d}
variable [Module ℚ V] {P : H → Map d V}
variable {p q r s : H → V}

lemma pair_tag (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {a b : H} (ha : S a) (hb : S b) (hm : Match K B p a b) :
    Tagged (n^3) (K^3) W (fun x =>
      (P a + P b) (Short.rat (T x)) - B (a+b) x - p x) := by
  have ht := ((h a ha).add (h b hb) hn).sub_from (g := B a + B b - B (a+b) - p) hm
  rw [show K*K*K=K^3 by ring] at ht
  apply ht.eq
  intro x
  simp only [LinearMap.add_apply,Pi.add_apply,Pi.sub_apply]
  abel

/-- The control needed when replacing the two partners of a fixed label. -/
theorem partner_difference (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {a b c e : H} {p : H → V} (ha : S a) (hb : S b) (hc : S c) (he : S e)
    (hm : Match K B p a b) (hm' : Match K B p c e) (hs : a+b = c+e) :
    TagsMap (n^27) (K^6) W T (P a + P b - (P c + P e)) := by
  have ht := (pair_tag hn h ha hb hm).sub (pair_tag hn h hc he hm')
    (hn.trans (Nat.le_self_pow (by decide) n))
  rw [← pow_mul,← pow_add] at ht
  have hs' : n^(3*3) ≤ n^27 := Nat.pow_le_pow_right (by omega) (by decide)
  apply (ht.mono hs' (le_refl (K^6))).eq
  intro x
  simp only [Pi.sub_apply,LinearMap.sub_apply,hs]
  abel

lemma unary_tag (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {a u : H} (ha : S a) (hu : S (a+u)) (hm : Match K B p a u) :
    Tagged (n^3) (K^3) W (fun x =>
      (P a - P (a+u)) (Short.rat (T x)) + B u x - p x) := by
  have ht := ((h a ha).sub (h (a+u) hu) hn).sub_from (g := B a + B u - B (a+u) - p) hm
  rw [show K*K*K=K^3 by ring] at ht
  apply ht.eq
  intro x
  simp only [LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply]
  abel

def unary (P : H → Map d V) (u a₀ a : H) := P a - P (a+u) - (P a₀ - P (a₀+u))

lemma unary_difference (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {a b u : H} (ha : S a) (hau : S (a+u)) (hb : S b) (hbu : S (b+u))
    (hm : Match K B p a u) (hm' : Match K B p b u) :
    TagsMap (n^9) (K^6) W T (unary P u b a) := by
  have ht := (unary_tag hn h ha hau hm).sub (unary_tag hn h hb hbu hm')
    (hn.trans (Nat.le_self_pow (by decide) n))
  rw [← pow_mul,← pow_add] at ht
  apply ht.eq
  intro x
  simp only [unary,Pi.sub_apply,LinearMap.sub_apply]
  abel

lemma triple_tag (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {t : Triple H} (ht : Frame K B S p q r s t) :
    Tagged (n^9) (K^5) W (fun x =>
      sumMap P t (Short.rat (T x)) - B (total t) x - p x - s x) := by
  have hs : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have h₁ := (h t.1 ht.1.1).add (h t.2.1 ht.1.2.1) hn
  have h₂ := (h t.2.2 ht.1.2.2).mono hs le_rfl
  have h₃ := h₁.add h₂ (hn.trans hs)
  have h₄ := image_pair (·+·) (f := B t.1 + B t.2.1 - B (t.1+t.2.1) - p)
    (g := B (t.1+t.2.1) + B t.2.2 - B (total t) - s) ht.2.1 ht.2.2.2.2
  have h₅ := h₃.sub_from h₄
  rw [← pow_mul,show K*K*K*(K*K)=K^5 by ring] at h₅
  apply h₅.eq
  intro x
  simp only [sumMap,LinearMap.add_apply,Pi.add_apply,Pi.sub_apply]
  abel

lemma triple_difference (hn : 2 ≤ n) (h : Observed n K B S T P W)
    {t t' : Triple H} (ht : Frame K B S p q r s t) (ht' : Frame K B S p q r s t')
    (hs : total t = total t') :
    TagsMap (n^27) (K^10) W T (sumMap P t - sumMap P t') := by
  have hh := (triple_tag hn h ht).sub (triple_tag hn h ht')
    (hn.trans (Nat.le_self_pow (by decide) n))
  rw [← pow_mul,← pow_add] at hh
  apply hh.eq
  intro x
  simp only [Pi.sub_apply,LinearMap.sub_apply,hs]
  abel

#print axioms partner_difference
#print axioms unary_difference
#print axioms triple_difference

end Compare
end Cyclic.Network
end
