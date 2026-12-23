import OrdersGowersNearFourColor
import OrdersOrderedMass

/-! On an integer graph of small doubling, the set of errors of
four-term relations is small. A single color then kills every error. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Spectrum
open Finset Cube Sharp
open scoped Classical Pointwise
set_option autoImplicit false
variable {a b : ℕ} {H : Type} [AddCommGroup H] [DecidableEq H]

def errors (T : Finset (H × ℤ)) : Finset ℤ :=
  ((2 • T - 2 • T).filter (fun z => z.1 = 0)).image Prod.snd

lemma point_mem {X Y : Type} (u : X → Y) {A : Finset X} {i : X} (hi : i ∈ A) :
    (i,u i) ∈ points u A := mem_image_of_mem (fun i => (i,u i)) hi

lemma error_mem {u : H → ℤ} {A : Finset H} {x y z w : H}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A) (h : x+y=z+w) :
    u x + u y - (u z + u w) ∈ errors (points u A) := by
  have hh (i) (hi : i ∈ A) : (i,u i) ∈ points u A := point_mem u hi
  unfold errors
  rw [two_smul]
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨sub_mem_sub (add_mem_add (hh x hx) (hh y hy))
    (add_mem_add (hh z hz) (hh w hw)),sub_eq_zero.mpr h⟩,rfl⟩

lemma error_count (u : H → ℤ) (A : Finset H) :
    let T := points u A
    len (errors T) * len A ≤ len (3 • T - 2 • T) := by
  intro T
  let f : ℤ × H → H × ℤ := fun z => (z.2, z.1 + u z.2)
  have hi : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    change (x,a+u x) = (y,b+u y) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel h) rfl
  have hs : ((errors T) ×ˢ A).image f ⊆ 3 • T - 2 • T := by
    intro z hz
    obtain ⟨⟨a,x⟩,hh,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_product.mp hh
    obtain ⟨⟨b,v⟩,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    change b = 0 at hb
    subst b
    obtain ⟨w,hw,r,hr,hwr⟩ := mem_sub.mp hv
    have ht : (x,u x) ∈ T := point_mem u hx
    rw [show (3:ℕ) = 2+1 from rfl,succ_nsmul]
    refine mem_sub.mpr ⟨_,add_mem_add hw ht,_,hr,?_⟩
    rw [add_sub_right_comm,hwr]
    simp [f]
  rw [← len_prod]
  unfold len
  rw [← card_image_of_injective _ hi]
  exact Nat.cast_le.mpr (card_le_card hs)

lemma errors_bound {u : H → ℤ} {A : Finset H} (ha : A.Nonempty)
    (hd : len (points u A - points u A) ≤ (2:ℝ)^b * len A) :
    (errors (points u A)).card ≤ 2^(b*5) := by
  have hp := len_pos ha
  have he : (points u A).Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos (α:=ℝ) |>.mp (show 0 < len (points u A) by rwa [len_points])
  have h := (error_count u A).trans (plunnecke _ he 3 2)
  rw [len_points] at h
  have hh := (div_le_iff₀ hp).mpr hd
  have hb : len (errors (points u A)) ≤ (2:ℝ)^(b*5) := by
    rw [pow_mul]
    exact le_of_mul_le_mul_right
      (h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (len_nonneg _) hp.le) hh 5) hp.le)) hp
  unfold len at hb
  exact_mod_cast hb

theorem thin [Fintype H] {u : H → ℤ} {A : Finset H}
    (ha : eps a ≤ pr (· ∈ A))
    (hd : len (points u A - points u A) ≤ (2:ℝ)^b * len A) :
    ∃ E : H → Prop, (∀ x, E x → x ∈ A) ∧ eps (a+(b*5+4)) ≤ pr E ∧ Freiman E u := by
  have hp := Cube.pr_exists ((eps_pos a).trans_le ha)
  obtain ⟨f,hf⟩ := color _ (errors_bound hp hd)
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j := b*5+4) (fun x => f (u x)) ha
  refine ⟨_,fun _ h => h.2,hi,?_⟩
  intro x y z w hx hy hz hw he
  exact hf _ _ _ _ (error_mem hx.2 hy.2 hz.2 hw.2 he)
    (hx.1.trans hz.1.symm) (hy.1.trans hw.1.symm)

#print axioms thin
end Cyclic.Orders.NearFour.Spectrum
end
