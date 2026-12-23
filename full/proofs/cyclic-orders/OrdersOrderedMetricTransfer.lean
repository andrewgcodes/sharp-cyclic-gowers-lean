import OrdersOrderedMetricBase
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable {s : ℕ} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] {C : Balls V}

theorem transfer_general {Y : Type} [Fintype Y] [Nonempty Y]
    (R : ℕ → Y → (H → Row r H U) → (H → Row s H V) → Prop)
    (hs : ∀ n y d f d' f', R n y d f → R n y d' f' → R (8*n) y (d-d') (f-f'))
    (hb : ∀ {n L : ℕ} (d f), 1 ≤ n → BottomErr r n d → Base s n L (C.near n) f →
      eps n ≤ pr (fun y => R n y d f) → Err 0 s (10*n) (C.near (10*n)) (fun _ => f))
    {F : Tab m s H V} {G : Tab m r H U}
    (hn : 1 ≤ n) (hF : Table m s n L (C.near n) F) (hG : E m r n G)
    (h : eps n ≤ pr (fun p : (Fin m → H) × Y => R n p.2 (G p.1) (F p.1))) :
    Err m s (restrictCost m*n) (C.near (restrictCost m*n)) F := by
  induction m generalizing n L with
  | zero =>
    obtain ⟨p,hp⟩ := choose_fibre h
    rw [Subsingleton.elim p Fin.elim0] at hp
    have hh := hb _ _ hn (E_zero.mp hG) (table_zero.mp hF) hp
    rwa [show (fun _ : Fin 0 → H => F Fin.elim0) = F from
      funext fun z => congrArg F (Subsingleton.elim _ _)] at hh
  | succ m ih =>
    obtain ⟨P,hp⟩ := E_succ.mp hG
    choose k hk using hp
    rw [← pr_cons_pair] at h
    obtain ⟨a,ha⟩ := collide_tag k hn h
    let j := (8*restrictCost m + 8)*n
    have hj : j = restrictCost m * (8*n) + 8*n := by unfold j; ring
    rw [restrictCost,mul_assoc]
    obtain ⟨_,Q,_,hq⟩ := table_succ.mp
      (hF.mono (by omega : n ≤ j) le_rfl (fun _ => C.mono (by omega : n ≤ j)))
    refine err_succ.mpr ((err_bounds C m s).atomAt (l := j) (by omega) (slice F) Q hq (slice F a) ?_)
    apply (eps_le (show 8*n ≤ j by omega)).trans
    apply ha.trans
    apply Cube.pr_mono
    intro b hb'
    have hg : E m r (8*n) (slice G b - slice G a) := by
      have h' := (hk b).sub (hk a)
      rw [hb'.1,sub_sub_sub_cancel_right] at h'
      exact h'.mono (by omega)
    have hf : Table m s (8*n) (L+L) (C.near (8*n)) (slice F b - slice F a) :=
      ((hF.slice b).sub (S := C.near (n+n)) (hF.slice a)
        (fun _ _ => C.minus)).mono (by omega) le_rfl (fun _ => C.mono (by omega))
    exact (err_bounds C m s).mono (ih (n := 8*n) (by omega) hf hg
      (hb'.2.trans (Cube.pr_mono (fun _ h' => hs n _ _ _ _ _ h'.1 h'.2)))) (by omega)

theorem Table.restricted {F G : Tab m r H V} (hn : 1 ≤ n)
    (hF : Table m r n L (C.near n) F) (hG : Err m r n (C.near n) G)
    (h : eps n ≤ pr (fun p => F p = G p)) :
    Err m r (restrictCost m*n) (C.near (restrictCost m*n)) F := by
  obtain ⟨g,hg,he⟩ := hG
  refine transfer_general (fun n (_ : Unit) d f => ∀ x z, C.near n (f x z - d x z))
    ?_ ?_ hn hF hg ?_
  · intro n _ d f d' f' h1 h2 x z
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact C.mono (by omega) (C.minus (h1 x z) (h2 x z))
  · intro n L d f hn hd _ hh
    obtain ⟨_,he⟩ := Cube.pr_exists ((eps_pos _).trans_le hh)
    exact ⟨fun _ => d,(E_zero.mpr hd).mono (by omega),fun _ x z => C.mono (by omega) (he x z)⟩
  · apply (h.trans (Cube.pr_pad _ Unit).ge).trans
    exact Cube.pr_mono fun p hp x z => by rw [hp];exact he _ _ _

variable [Module ℚ U]
theorem Table.promote_mod {F : Tab m (r+1) H V} {G : Tab m r H U}
    (N : H → U →ₗ[ℚ] V) (hn : 1 ≤ n) (hF : Table m (r+1) n L (C.near n) F)
    (hG : E m r n G)
    (h : eps n ≤ pr (fun p : (Fin m → H) × H => tag (pointBalls H C) r n
      (fun z x => F p.1 x (Fin.cons p.2 z) - N p.2 (G p.1 x z)))) :
    Err m (r+1) (restrictCost m*n) (C.near (restrictCost m*n)) F := by
  refine transfer_general (fun n a d f => tag (pointBalls H C) r n
      (fun z x => f x (Fin.cons a z) - N a (d x z))) ?_
    (fun _ _ hh hd hf ha => promote_base N hh hf hd ha) hn hF hG h
  intro n a d f d' f' h1 h2
  have b := tag_bounds (H := H) (pointBalls H C) r
  convert b.mono (b.sub h1 h2) (by omega : n+n ≤ 8*n) using 1
  funext z x
  simp only [Pi.sub_apply,map_sub]
  abel

theorem Table.promote {F : Tab m (r+1) H V} {G : Tab m r H U}
    (N : H → U →ₗ[ℚ] V) (hn : 1 ≤ n) (hF : Table m (r+1) n L (C.near n) F)
    (hG : E m r n G)
    (h : eps n ≤ pr (fun p : (Fin m → H) × H =>
      ∀ x z, F p.1 x (Fin.cons p.2 z) = N p.2 (G p.1 x z))) :
    Err m (r+1) (restrictCost m*n) (C.near (restrictCost m*n)) F := by
  apply Table.promote_mod N hn hF hG
  refine h.trans (Cube.pr_mono ?_)
  intro p hp
  simp only [hp,sub_self]
  exact (tag_bounds (pointBalls H C) r).zero _

end Cyclic.Orders.Coefficients
end
