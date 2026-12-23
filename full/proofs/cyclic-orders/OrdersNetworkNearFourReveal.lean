import OrdersNetworkNearFourBox
import OrdersNetworkNearFourContract

/-! Reveal only the private summand. Conditioned on it, the remaining
test is on the shared box up to a translation. No properness of the
two boxes, or independence of the two summands, is needed. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

variable {d e : ℕ} {U : Fin d → G} {W : Fin e → G}

lemma reveal {r : ℕ} (hr : r ≤ 2^n) (hx : Supported X (joint U W r))
    (hw : cap Z (box W r) ≤ ε) :
    Z.cost X ≤ ((n:ℝ)+2)*d + ε := by
  have sel (x : G) : ∃ y : G, 0 < X.mass x → box U r y ∧ box W r (x-y) := by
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
    have hs : Supported Y (box W r) := by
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

lemma cap_mono (Z : Law G) (h : ∀ x, s x → u x) : cap Z s ≤ cap Z u :=
  cap_le (cap_nn _ _) (fun _ hX => le_cap Z (fun x hx => h x (hX x hx)))

omit [Fintype I] in
lemma seed {B T R : ℕ} (hB : 1 ≤ B) (hT : B*(B*(B*T)) ≤ 2^R)
    (hb : ((R:ℝ)+2)*(d+e) < (B:ℝ)*ε) (hp : 0 < ε)
    (P : I → Fin d → G) (W : Fin e → G) :
    ∃ (Z : Law G) (Y : I → Law G),
      Input (fun i => joint (P i) W) Y Z B T ε ∧
      (∀ m, m ≤ B → (convPow Z m).H ≤ ((R:ℝ)+2)*e) ∧
      (∀ i, Z.cost (Y i) ≤ ((R:ℝ)+2)*d + ε) := by
  have h₁ : B*(B*T) ≤ 2^R := (Nat.le_mul_of_pos_left _ hB).trans hT
  have h₂ : B*T ≤ B*(B*T) := Nat.le_mul_of_pos_left _ hB
  have hj (i) (X : Law G) (hx : Supported X (joint (P i) W (B*T))) :
      X.H < (B:ℝ)*ε :=
    (entropy_joint (P:=P i) (W:=W) (n:=R) (Z:=X) (fun x h =>
      (add_joint _ _).2.1 (h₂.trans h₁) x (hx x h))).trans_lt hb
  have hw (X : Law G) (hx : Supported X (box W (B*(B*T)))) :
      X.H < (B:ℝ)*ε := by
    have ht := entropy_box (P:=W) (n:=R) (Z:=X) (fun x h =>
      (add_box _).2.1 h₁ x (hx x h))
    exact ht.trans_lt (lt_of_le_of_lt (by gcongr; simp) hb)
  obtain ⟨Z,hZ,hmask⟩ := greedy (Law.pure 0) (add_box W) (B*T) B hp hw
  rw [zero_conv] at hmask
  choose Y hY htest using fun i => greedy Z (add_joint (P i) W) T B hp (hj i)
  refine ⟨Z,Y,⟨fun i => add_joint _ _,hp,hj,htest⟩,?_,?_⟩
  · intro m hm
    have he := power_support (add_box W) hZ m
    exact entropy_box (P:=W) (fun x h => (add_box _).2.1
      ((Nat.mul_le_mul_right _ hm).trans hT) x (he x h))
  · intro i
    exact reveal (U:=P i) (W:=W) (X:=Y i) (n:=R)
      (h₂.trans h₁) (hY i) hmask

#print axioms reveal
#print axioms seed
end Mask
end Cyclic.Orders.NearFour
end
