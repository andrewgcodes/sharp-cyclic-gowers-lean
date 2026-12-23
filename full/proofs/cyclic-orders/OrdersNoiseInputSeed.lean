import OrdersNoiseRelativeIterate

/-! Reveal one private summand. Conditional on its
value, the remaining shifts can be arbitrary elements of the
background error set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable {d e r R : ℕ} {U : Fin d → G} {W : Fin e → G} {A : ℕ → G → Prop}

section
def expand (U : Fin d → G) (A : ℕ → G → Prop) (r : ℕ) (x : G) :=
  ∃ y z, box U r y ∧ A r z ∧ y+z=x

omit [Fintype G] in
lemma additive (U : Fin d → G) (h : Mask.Additive A) : Mask.Additive (expand U A) := by
  have hb := add_box U
  refine ⟨fun r => ⟨0,0,hb.1 r,h.1 r,zero_add _⟩,?_,?_⟩
  · rintro r s hrs x ⟨y,z,hy,hz,rfl⟩
    exact ⟨_,_,hb.2.1 hrs y hy,h.2.1 hrs z hz,rfl⟩
  rintro r s y z ⟨a,b,ha,hb',rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨_,_,hb.2.2 ha hc,h.2.2 hb' hd,add_add_add_comm _ _ _ _⟩

lemma reveal_private {r : ℕ} (hr : r ≤ 2^n) (hx : Supported X (expand U A r))
    (hw : cap Z (A r) ≤ ε) :
    Z.cost X ≤ ((n:ℝ)+2)*d + ε := by
  have sel (x : G) : ∃ y : G, 0 < X.mass x → box U r y ∧ A r (x-y) := by
    by_cases h : 0 < X.mass x
    · obtain ⟨y,z,hy,hz,rfl⟩ := hx x h
      exact ⟨y,fun _ => ⟨hy,by rwa [add_sub_cancel_left]⟩⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  choose f hf using sel
  let K := fun i => Z.conv (X.post f i)
  have he : Z.conv X = (X.map f).bind K := by
    apply Law.avg_ext
    intro g
    simp only [K,Law.avg_conv,Law.avg_bind]
    rw [Law.avg_swap (X.map f)]
    exact congrArg Z.avg (funext fun z => by simpa only [Law.avg_bind,Law.bind_post] using
      (Law.avg_bind (X.map f) (X.post f) (fun x => g (z+x))))
  have hy : Supported (X.map f) (box U (2^n)) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (X.map_support f i).mp hi
    exact (add_box U).2.1 hr _ (hf x hx).1
  have ht (i : G) (hi : 0 < (X.map f).mass i) : (K i).H ≤ Z.H + ε := by
    let Y := (X.post f i).map (fun x => x-i)
    have hs : Supported Y (A r) := by
      intro y h
      obtain ⟨x,hx,rfl⟩ := ((X.post f i).map_support _ y).mp h
      obtain ⟨hfx,hp⟩ := X.post_support f hi hx
      rw [← hfx]
      exact (hf x hp).2
    have heq : (K i).map (fun x => x-i) = Z.conv Y := by
      apply Law.avg_ext
      intro g
      simp only [K,Y,Law.avg_map,Law.avg_conv,add_sub_assoc]
    have hH := (le_cap Z hs).trans hw
    rw [Law.cost,← heq,Law.H_map_inj _ _ (fun _ _ he => sub_left_injective he)] at hH
    linarith
  have h := ((X.map f).IC_le K).trans (entropy_box hy)
  have ha := (X.map f).avg_of_le ht
  rw [Law.IC] at h
  rw [Law.cost,he]
  linarith


lemma lift_cap (h : cap Z (A r) ≤ ε) (hr : r ≤ 2^n) (U : Fin d → G) :
    cap Z (expand U A r) ≤ ((n:ℝ)+2)*d + ε := by
  have he := (cap_nn _ _).trans h
  exact cap_le (by positivity) fun _ hx => reveal_private hr hx h

#print axioms reveal_private
#print axioms lift_cap
end

/-! Add the common box to the error law first and
then smooth each private box. Only relative entropy is charged,
including for convolution powers. -/
section
omit [Fintype I] in
theorem seed_boxes (hB : 1 ≤ B) (hT : B*(B*(B*T)) ≤ 2^R)
    (hb : ((R:ℝ)+2)*(d+e)+ε < (B:ℝ)*ε) (hp : 0 < ε)
    (P : I → Fin d → G) (W : Fin e → G)
    (hA : Mask.Additive A) (η : Law G) (hη : cap η (A (B*(B*(B*T)))) ≤ ε) :
    ∃ (Z : Law G) (Y : I → Law G),
      Seed (fun i => expand (P i) (expand W A)) Y (η.conv Z) B T ε ∧
      (∀ m, 1 ≤ m → m ≤ B → (convPow (η.conv Z) m).H ≤
        (convPow η m).H + (((R:ℝ)+2)*e+ε)) ∧
      (∀ i, (η.conv Z).cost (Y i) ≤ ((R:ℝ)+2)*d + ε) := by
  have h₁ : B*(B*T) ≤ 2^R := (Nat.le_mul_of_pos_left _ hB).trans hT
  have h₂ : B*T ≤ B*(B*T) := Nat.le_mul_of_pos_left _ hB
  have h₃ : B*(B*T) ≤ B*(B*(B*T)) := Nat.le_mul_of_pos_left _ hB
  have hw := additive W hA
  have hw' := lift_cap hη hT W
  have hsmall : ((R:ℝ)+2)*e+ε < (B:ℝ)*ε := by
    rw [mul_add] at hb
    have hx : 0 ≤ ((R:ℝ)+2)*d := by positivity
    linarith
  obtain ⟨Z,hZ,hmask⟩ := greedy_relative η hw (B*T) B hp (fun X hX =>
    ((le_cap η hX).trans ((cap_mono η (hw.2.1 h₃)).trans hw')).trans_lt hsmall)
  have hj (i) (X : Law G) (hx : Supported X (expand (P i) (expand W A) (B*T))) :
      (η.conv Z).cost X < (B:ℝ)*ε := by
    apply (reveal_private (h₂.trans h₁) hx hmask).trans_lt
    apply lt_of_le_of_lt _ hb
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) le_rfl
  choose Y hY htest using fun i =>
    greedy_relative (η.conv Z) (additive (P i) hw) T B hp (hj i)
  refine ⟨Z,Y,⟨fun i => additive (P i) hw,hp,hj,htest⟩,?_,
    fun i => reveal_private (h₂.trans h₁) (hY i) hmask⟩
  intro m hm hm'
  have hZ' := power_support hw hZ m
  have hx := (convPow_diminish η (convPow Z m) hm).trans
    ((le_cap _ hZ').trans ((cap_mono η (hw.2.1 (Nat.mul_le_mul_right (B*(B*T)) hm'))).trans hw'))
  rw [convPow_conv]
  exact sub_le_iff_le_add'.mp hx

#print axioms seed_boxes
end

end Cyclic.Orders.Joint.Smoothed
end
