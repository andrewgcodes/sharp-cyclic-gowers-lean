import OrdersResponseSource

/-! A signed translate in each live slot preserves exact line
identities on the actual projection. No rectangular completion of
the projected domain is assumed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V]

def LinearOnSums (g : H → H) :=
  ∀ a b c d : H, a+b=c+d → g a + g b = g c + g d

lemma fixed (h : H) : LinearOnSums (fun a => h-a) := by
  intro a b c d he
  rw [sub_add_sub_comm,sub_add_sub_comm,he]

lemma slide (h : H) : LinearOnSums (fun a => a+h) := by
  intro a b c d he
  rw [add_add_add_comm a,add_add_add_comm c,he]

lemma stay : LinearOnSums (fun a : H => a) := fun _ _ _ _ h => h

lemma pair_map {S T : H × H → Prop} {F : H → H → V} {g h : H → H}
    (ht : Separate T F) (hg : LinearOnSums g) (hh : LinearOnSums h)
    (he : ∀ a b, S (a,b) → T (g a,h b)) :
    Separate S (fun a b => F (g a) (h b)) := by
  constructor
  · intro x a b c d ha hb hc hd hx
    exact ht.1 (g x) _ _ _ _ (he x a ha) (he x b hb) (he x c hc) (he x d hd) (hh _ _ _ _ hx)
  intro y a b c d ha hb hc hd hx
  exact ht.2 (h y) _ _ _ _ (he a y ha) (he b y hb) (he c y hc) (he d y hd) (hg _ _ _ _ hx)

lemma pair_add {S : H × H → Prop} {F G : H → H → V} (hf : Separate S F)
    (hg : Separate S G) : Separate S (fun a b => F a b + G a b) := by
  constructor
  · intro x a b c d ha hb hc hd he
    rw [add_add_add_comm,add_add_add_comm (F x c),hf.1 x _ _ _ _ ha hb hc hd he,
      hg.1 x _ _ _ _ ha hb hc hd he]
  intro y a b c d ha hb hc hd he
  rw [add_add_add_comm,add_add_add_comm (F c y),hf.2 y _ _ _ _ ha hb hc hd he,
    hg.2 y _ _ _ _ ha hb hc hd he]

lemma pair_sub {S : H × H → Prop} {F G : H → H → V} (hf : Separate S F)
    (hg : Separate S G) : Separate S (fun a b => F a b - G a b) := by
  constructor
  · intro x a b c d ha hb hc hd he
    rw [sub_add_sub_comm,sub_add_sub_comm (F x c),hf.1 x _ _ _ _ ha hb hc hd he,
      hg.1 x _ _ _ _ ha hb hc hd he]
  intro y a b c d ha hb hc hd he
  rw [sub_add_sub_comm,sub_add_sub_comm (F c y),hf.2 y _ _ _ _ ha hb hc hd he,
    hg.2 y _ _ _ _ ha hb hc hd he]

def fstDom (D : Point H → Prop) (z : H × H) := ∃ a, D (a,z.1,z.2)
def sndDom (D : Point H → Prop) (z : H × H) := ∃ b, D (z.1,b,z.2)
def trdDom (D : Point H → Prop) (z : H × H) := ∃ w, D (z.1,z.2,w)

variable {D : Point H → Prop} {F : Point H → V}

lemma row₁ (h : Separate3 D F) (c d : Point H) :
    Separate (fstDom (Full D c d)) (firstRow F c d) := by
  have hh (v : H) : Separate (fun z => D (v,z.1,z.2)) (fun a b => F (v,a,b)) :=
    ⟨h.third v,fun w => h.second v w⟩
  refine pair_add (pair_map (hh c.1) stay stay ?_)
    (pair_map (hh d.1) stay stay ?_)
  · rintro b w ⟨a,ha⟩
    exact ha _ _ _ (by simp) (by simp) (by simp)
  rintro b w ⟨a,ha⟩
  exact ha _ _ _ (by simp) (by simp) (by simp)

lemma row₂ (h : Separate3 D F) (c d : Point H) :
    Separate (sndDom (Full D c d)) (secondRow F c d) := by
  have hh (v : H) : Separate (fun z => D (z.1,v,z.2)) (fun a w => F (a,v,w)) :=
    ⟨fun a => h.third a v,fun w => h.first v w⟩
  refine pair_add (pair_map (hh c.2.1) (fixed (c.1+d.1)) stay ?_)
    (pair_map (hh d.2.1) (fixed (c.1+d.1)) stay ?_)
  · rintro a w ⟨b,hb⟩
    exact hb _ _ _ (by simp) (by simp) (by simp)
  rintro a w ⟨b,hb⟩
  exact hb _ _ _ (by simp) (by simp) (by simp)

lemma row₃ (h : Separate3 D F) (c d : Point H) :
    Separate (trdDom (Full D c d)) (thirdRow F c d) := by
  have hh (v : H) : Separate (fun z => D (z.1,z.2,v)) (fun a b => F (a,b,v)) :=
    ⟨fun a => h.second a v,fun b => h.first b v⟩
  refine pair_add (pair_map (hh c.2.2) (fixed (c.1+d.1)) (fixed (c.2.1+d.2.1)) ?_)
    (pair_map (hh d.2.2) (fixed (c.1+d.1)) (fixed (c.2.1+d.2.1)) ?_)
  · rintro a b ⟨w,hw⟩
    exact hw _ _ _ (by simp) (by simp) (by simp)
  rintro a b ⟨w,hw⟩
  exact hw _ _ _ (by simp) (by simp) (by simp)

end Cyclic.Orders.Joint.Response
end
