import OrdersOrderedMetricBasic
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

open Counting
variable [Fintype H] [AddCommGroup H] [AddCommGroup V] [AddCommGroup U]
theorem atomWide {R : ℕ → V → Prop} (b : Bounds R)
    (hl : 1 ≤ l) (F : H → V) (P : Ordered.Idx (2*l) → V)
    (hp : ∀ t u, ∃ i, R (2*l) (F t + F u - F (t+u) - P i))
    (h : eps l ≤ pr (fun t => R (2*l) (F t))) :
    ∃ Q : Ordered.Idx (10*l) → V, ∀ t, ∃ i, R (10*l) (F t - Q i) := by
  obtain ⟨v,_,_,hv⟩ := tag_cover h
  have hc : size (Ordered.Idx (l+1) × Ordered.Idx (2*l) × Ordered.Idx (2*l)) ≤ 2^(10*l) := by
    rw [size_prod,size_prod,idx_size',idx_size',← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨d,hd⟩ := decode hc
  refine ⟨fun i => F (v (d i).1) + P (d i).2.1 - P (d i).2.2,fun t => ?_⟩
  obtain ⟨i,p,q,hs,ht,he,_⟩ := hv t
  obtain ⟨a,ha⟩ := hp t q
  obtain ⟨c,hc⟩ := hp (v i) p
  obtain ⟨j,hj⟩ := hd (i,a,c)
  refine ⟨j,?_⟩
  simp only [hj]
  rw [he] at ha
  apply b.mono (a := (2*l+2*l)+(2*l+2*l)) _ (by omega)
  convert b.add (b.sub ha hc) (b.sub hs ht) using 1
  abel


variable [Module ℚ V] [Module ℚ U]

theorem promote_base {C : Balls V} {F : H → Row (r+1) H V} {G : H → Row r H U}
    (N : H → U →ₗ[ℚ] V) (hn : 1 ≤ n) (hf : Base (r+1) n L (C.near n) F)
    (hg : BottomErr r n G) (h : eps n ≤ pr (fun a =>
      tag (pointBalls H C) r n (fun z x => F x (Fin.cons a z) - N a (G x z)))) :
    Err 0 (r+1) (10*n) (C.near (10*n)) (fun _ => F) := by
  obtain ⟨P,k,hk⟩ := hg
  let b := Function.invFun k
  let X := fun z x => F x z - F (b (k x)) z
  let M := xDiff k (LinearMap.id (R := ℚ) (M := V))
  have hm (v : H → V) (hv : ∀ x, C.near n (v x)) :
      (pointBalls H C).near (2*n) (M v) := by
    rw [two_mul]
    exact fun x => C.minus (hv x) (hv _)
  have hA : chain (pointBalls H C) (r+1) (2*n) X :=
    liftOK hf.2 (by omega) M (fun _ _ => map_sub M _ _) (fun _ _ => trivial) hm
  obtain ⟨_,A,_,hP⟩ := chain_succ.mp hA
  have hd : eps n ≤ pr (fun a => tag (pointBalls H C) r (2*n) (slice X a)) := by
    refine h.trans (Cube.pr_mono ?_)
    intro a ha
    let Y : Row r H (H → V) := fun z x => F x (Fin.cons a z) - N a (P (k x) z)
    have hy : PrefixErr r (2*n) (fun v : H → V => ∀ x, C.near n (v x)) Y := by
      have hh := hk.map (LinearMap.pi fun x => (N a).comp (LinearMap.proj x))
      have h' : PrefixErr r (2*n) (fun v : H → V => ∀ x, C.near n (v x))
          ((fun z x => F x (Fin.cons a z) - N a (G x z)) +
            fun z x => N a (G x z - P (k x) z)) := by
        apply PrefixErr.combine ha hh (by omega) (· + ·) (by intro a b c d;dsimp only;abel)
        intro p q hp hq
        rw [hq,add_zero]
        exact hp
      convert h' using 1
      funext z x
      simp only [Y,Pi.add_apply,map_sub]
      abel
    unfold tag
    convert liftErr hy le_rfl M (fun _ _ => map_sub M _ _) hm using 1
    funext z x
    change F x (Fin.cons a z) - F (b (k x)) (Fin.cons a z) =
      Y z x - Y z (b (k x))
    simp only [Y,show k (b (k x)) = k x from Function.invFun_eq ⟨x,rfl⟩,sub_sub_sub_cancel_right]
  have hx : tag (pointBalls H C) (r+1) (10*n) X :=
    atomWide (tag_bounds (pointBalls H C) r) hn (slice X) A hP hd
  let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 10*n))
  have hi : Function.Injective e := Fin.castLE_injective _
  exact err_zero.mpr ⟨fun i => F (b (Function.invFun e i)),fun x => e (k x),by
    simp only [Function.leftInverse_invFun hi _]
    exact hx⟩

end Cyclic.Orders.Coefficients
end
