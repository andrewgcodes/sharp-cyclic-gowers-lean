import OrdersOrderedAtom
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Cube
variable {s : ℕ} [AddCommGroup H] [Fintype H] [AddCommGroup V] [AddCommGroup U]

def restrictCost : ℕ → ℕ
  | 0 => 10
  | m+1 => 10*(8*restrictCost m + 8)

theorem promote_general {Y : Type} [Fintype Y] [Nonempty Y]
    (R : Y → (H → Row r H U) → (H → Row s H V) → Prop)
    (hs : ∀ y d f d' f', R y d f → R y d' f' → R y (d-d') (f-f'))
    (hb : ∀ {n : ℕ} (d f), 1 ≤ n → BottomErr r n d → Bottom s n f →
      eps n ≤ pr (fun y => R y d f) → BottomErr s (10*n) f)
    {F : Tab m s H V} {G : Tab m r H U}
    (hl : 1 ≤ l) (hF : B m s l F) (hG : E m r l G)
    (h : eps l ≤ pr (fun p : (Fin m → H) × Y => R p.2 (G p.1) (F p.1))) :
    E m s (restrictCost m*l) F := by
  induction m generalizing l with
  | zero =>
    obtain ⟨p,hp⟩ := choose_fibre h
    rw [Subsingleton.elim p Fin.elim0] at hp
    exact E_zero.mpr (hb _ _ hl (E_zero.mp hG) (B_zero.mp hF) hp)
  | succ m ih =>
    obtain ⟨P,hp⟩ := E_succ.mp hG
    choose k hk using hp
    rw [← pr_cons_pair] at h
    obtain ⟨a,ha⟩ := collide_tag k hl h
    let j := (8*restrictCost m + 8)*l
    have hj : j = restrictCost m * (8*l) + 8*l := by unfold j; ring
    rw [restrictCost,mul_assoc]
    obtain ⟨_,Q,_,hq⟩ := B_succ.mp (hF.mono (by omega : l ≤ j))
    refine E_succ.mpr (ebounds.atomAt (l := j) (by omega) (slice F) Q hq (slice F a) ?_)
    apply (eps_le (show 8*l ≤ j by omega)).trans
    apply ha.trans
    apply pr_mono
    intro b hb'
    have hg : E m r (8*l) (slice G b - slice G a) := by
      have h' := (hk b).sub (hk a)
      rw [hb'.1,sub_sub_sub_cancel_right] at h'
      exact h'.mono (by omega)
    refine (ih (l := 8*l) (by omega) (((hF.slice b).sub (hF.slice a)).mono (by omega)) hg
      (hb'.2.trans (pr_mono ?_))).mono (by omega)
    exact fun _ h' => hs _ _ _ _ _ h'.1 h'.2

theorem B.restricted {F G : Tab m r H V}
    (hl : 1 ≤ l) (hF : B m r l F) (hG : E m r l G)
    (h : eps l ≤ pr (fun p => F p = G p)) : E m r (restrictCost m*l) F := by
  refine promote_general (fun (_ : Unit) d f => f = d)
    (by rintro _ _ _ _ _ rfl rfl; rfl) ?_ hl hF hG ?_
  · intro n d f _ hd _ hh
    obtain ⟨_,he⟩ := pr_exists ((eps_pos _).trans_le hh)
    exact he.symm ▸ hd.mono (by omega)
  · exact h.trans (pr_pad (fun p => F p = G p) Unit).ge

variable [Module ℚ U] [Module ℚ V]

def xDiff (k : H → Ordered.Idx l) (N : U →ₗ[ℚ] V) : (H → U) →ₗ[ℚ] (H → V) where
  toFun g x := N (g x) - N (g (Function.invFun k (k x)))
  map_add' f g := by funext x; simp only [Pi.add_apply,map_add]; abel
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

theorem Bottom.promote {F : H → Row (r+1) H V} {G : H → Row r H U}
    (N : H → U →ₗ[ℚ] V) (hl : 1 ≤ l) (hF : Bottom (r+1) l F) (hG : BottomErr r l G)
    (h : eps l ≤ pr (fun a => ∀ x z, F x (Fin.cons a z) = N a (G x z))) :
    BottomErr (r+1) (10*l) F := by
  obtain ⟨P,k,hk⟩ := hG
  let b := Function.invFun k
  have hA := hF.2.map (xDiff k (LinearMap.id (R := ℚ) (M := V)))
  have hD : D (r+1) (10*l) (fun z x => F x z - F (b (k x)) z) := by
    refine A.atom hl hA (h.trans (pr_mono ?_))
    intro a ha
    convert hk.map (xDiff k (N a)) using 1
    funext z x
    change F x (Fin.cons a z) - F (b (k x)) (Fin.cons a z) =
      N a (G x z - P (k x) z) - N a (G (b (k x)) z - P (k (b (k x))) z)
    rw [ha,ha,show k (b (k x)) = k x from Function.invFun_eq ⟨x,rfl⟩,
      map_sub,map_sub,sub_sub_sub_cancel_right]
  let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l ≤ 10*l))
  have hi : Function.Injective e := Fin.castLE_injective _
  exact ⟨fun i => F (b (Function.invFun e i)),fun x => e (k x),by
    simp only [Function.leftInverse_invFun hi _]
    exact hD⟩

theorem B.promote {F : Tab m (r+1) H V} {G : Tab m r H U}
    (N : H → U →ₗ[ℚ] V) (hl : 1 ≤ l) (hF : B m (r+1) l F) (hG : E m r l G)
    (h : eps l ≤ pr (fun p : (Fin m → H) × H =>
      ∀ x z, F p.1 x (Fin.cons p.2 z) = N p.2 (G p.1 x z))) :
    E m (r+1) (restrictCost m*l) F := by
  refine promote_general (fun a d f => ∀ x z, f x (Fin.cons a z) = N a (d x z))
    ?_ (fun d f hh hd hf ha => hf.promote N hh hd ha) hl hF hG h
  intro a d f d' f' h1 h2 x z
  simp only [Pi.sub_apply,h1,h2,map_sub]

end Cyclic.Orders.Ordered
end
