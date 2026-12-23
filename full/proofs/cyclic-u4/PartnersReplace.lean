import PartnersSetup

/-! The replacement identity on the two annihilators. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

def nextBits (b : ℕ) := 60 * (b+60) * 3 * 3

def fixed (J : Triple H → Map d V) (w a s : H) := J (a,w,s-a-w)
def unary₁ (j : H → H → Map d V) (t : Triple H) := j t.1 (total t)
def unary₂ (j : H → H → Map d V) (t : Triple H) := j t.2.1 (total t)
def unary₃ (j : H → H → Map d V) (t : Triple H) := j t.2.2 (total t)

omit [Fintype H] in
lemma fixed_eq (J : Triple H → Map d V) (w a x y : H) :
    unary₁ (fixed J w) (a,x,y) = J (a,w,x+y-w) := by
  unfold unary₁ fixed total
  dsimp only
  rw [show a+x+y-a = x+y by abel]

omit [Fintype H] in
theorem replacement_identity {a x y w : H} {D : Triple H → Forms (X d)}
    (h : Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ (a,x,y))
    (h' : Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ (a,w,x+y-w))
    {u v : X d} (hu : u ∈ (A₁ a).dualCoannihilator)
    (hv : v ∈ (joined Z A₂ A₃ D (x,y,w)).dualCoannihilator) :
    residual P (unary₁ (fixed J₁ w)) J₂ J₃ (a,x,y) (u+v) =
      residual P J₁ J₂ J₃ (a,x,y) u + residual P J₁ J₂ J₃ (a,w,x+y-w) v +
        difference P (x,y,w) v := by
  simp only [joined,Submodule.dualCoannihilator_sup_eq,Submodule.mem_inf] at hv
  obtain ⟨⟨⟨⟨⟨_,hb⟩,hc⟩,hb'⟩,hc'⟩,_⟩ := hv
  rw [map_add]
  simp only [residual, fixed_eq, sumMap, difference, LinearMap.add_apply,LinearMap.sub_apply,
    h.first.1 _ hu,h'.first.1 _ hu,h.second.1 _ hb,h.third.1 _ hc,
    h'.second.1 _ hb',h'.third.1 _ hc']
  abel

omit [Module ℚ V] in
lemma estimate_three {i : ℕ} (hi : 2 ≤ i) {Q : Fin r → V} {x y z : V}
    (hx : Network.Box (2^((i^60)^b)) Q x)
    (hy : Network.Box (2^((i^60)^b)) Q y)
    (hz : Network.Box (2^((i^60)^60)) Q z) :
    Network.Box (2^(i^(nextBits b))) Q (x+y+z) := by
  have h60 := hi.trans (nat_ge hi (by decide : 1 ≤ 60))
  have hp := lt_of_lt_of_le (by decide : 0 < 2) h60
  have he := Nat.pow_le_pow_right hp (Nat.le_add_right b 60)
  have he' := Nat.pow_le_pow_right hp (Nat.le_add_left 60 b)
  have hi' := h60.trans (nat_ge h60 (show 1 ≤ b+60 by omega))
  have h3 := nat_ge hi' (by decide : 1 ≤ 3)
  have hr := box_add_bits hi' (box_bits_mono hx he) (box_bits_mono hy he)
  unfold nextBits
  rw [pow_mul i _ 3,pow_mul i _ 3,pow_mul i 60 (b+60)]
  exact box_add_bits (hi'.trans h3) hr (box_bits_mono hz (he'.trans h3))

#print axioms replacement_identity
#print axioms estimate_three


omit [Fintype H] in
theorem Valid.replace {a x y w : H} {D : Triple H → Forms (X d)}
    (hm : 2 ≤ m)
    (h : Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ (a,x,y))
    (h' : Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ (a,w,x+y-w))
    (hd : Estimate m 60 (D (x,y,w)) W (difference P (x,y,w)))
    (hw : ∀ s v M, Network.Box M W v → Network.Box M (U s) v)
    (hz : Z ≤ Z')
    (hsplit : ∀ l ≥ m^25, ∀ z ∈ Z'.dualCoannihilator, SmallVec (2^l) z →
      ∃ u v, u ∈ (A₁ a).dualCoannihilator ∧
        v ∈ (joined Z A₂ A₃ D (x,y,w)).dualCoannihilator ∧ u + v = z ∧
        SmallVec (2^(l^60)) u ∧ SmallVec (2^(l^60)) v) :
    Valid (m^25) (nextBits b) L U P A₁ A₂ A₃ Z' (unary₁ (fixed J₁ w)) J₂ J₃ (a,x,y) := by
  refine ⟨by rw [fixed_eq]; exact h'.first,h.second,h.third,?_⟩
  intro l hl z hZ hsmall
  have hml := (nat_ge hm (by decide : 1 ≤ 25)).trans hl
  have h2 := hm.trans hml
  have hml' := hml.trans (nat_ge h2 (by decide : 1 ≤ 60))
  obtain ⟨u,v,hu,hv,hz',hsu,hsv⟩ := hsplit l hl z hZ hsmall
  have hv' := hv
  simp only [joined,Submodule.dualCoannihilator_sup_eq,Submodule.mem_inf] at hv'
  obtain ⟨⟨⟨⟨⟨hv₀,_⟩,_⟩,_⟩,_⟩,hvD⟩ := hv'
  have hu₀ : u ∈ Z.dualCoannihilator := by
    rw [eq_sub_of_add_eq hz']
    exact Z.dualCoannihilator.sub_mem (Submodule.dualCoannihilator_anti hz hZ) hv₀
  rw [← hz',replacement_identity h h' hu hv]
  have hrv := h'.rem _ hml' v hv₀ hsv
  rw [show total (a,w,x+y-w) = total (a,x,y) by unfold total; dsimp; abel] at hrv
  exact estimate_three h2 (h.rem _ hml' u hu₀ hsu) hrv (hw _ _ _ (hd _ hml' v hvD hsv))

def turn : Triple H ≃ Triple H where
  toFun t := (t.2.2,t.1,t.2.1)
  invFun t := (t.2.1,t.2.2,t.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype H] [AddCommGroup H] in
lemma turn_apply (t : Triple H) : turn t = (t.2.2,t.1,t.2.1) := rfl

omit [Fintype H] in
lemma total_turn (t : Triple H) : total (turn t) = total t := by
  simp only [total,turn_apply]
  abel

omit [Fintype H] in
theorem Valid.turn {t : Triple H}
    (h : Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ (Partners.turn t)) :
    Valid m b L U P A₂ A₃ A₁ Z (J₂ ∘ Partners.turn) (J₃ ∘ Partners.turn)
      (J₁ ∘ Partners.turn) t := by
  refine ⟨h.second,h.third,h.first,?_⟩
  have hr := h.rem
  have he : residual P (J₂ ∘ Partners.turn) (J₃ ∘ Partners.turn) (J₁ ∘ Partners.turn) t =
      residual P J₁ J₂ J₃ (Partners.turn t) := by
    simp only [residual,Function.comp_apply,sumMap,turn_apply]
    abel
  rw [he,← total_turn t]
  exact hr

omit [Fintype H] in
lemma first_turn (j : H → H → Map d V) : unary₁ j ∘ turn = unary₃ j := by
  funext t
  simp only [Function.comp_apply,unary₁,unary₃,total_turn]
  rfl

omit [Fintype H] in
lemma second_turn (j : H → H → Map d V) : unary₂ j ∘ turn = unary₁ j := by
  funext t
  simp only [Function.comp_apply,unary₁,unary₂,total_turn]
  rfl

omit [Fintype H] in
lemma third_turn (j : H → H → Map d V) : unary₃ j ∘ turn = unary₂ j := by
  funext t
  simp only [Function.comp_apply,unary₂,unary₃,total_turn]
  rfl

#print axioms Valid.replace
#print axioms Valid.turn

end Cyclic.Partners
end
