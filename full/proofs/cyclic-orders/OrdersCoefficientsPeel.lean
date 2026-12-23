import OrdersCoefficientsPanels

/-! Remove an ordered tag by fixing one alternative in its own coordinate.
The frozen slice still has all line tests. Its box is common to all
remaining inputs and uses genuine labels. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open Return (Steps turn push join)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n m l j r d s t C c : ℕ}

def PeelAt (m r c : ℕ) : Prop :=
  ∀ {n l d t : ℕ}, 2 ≤ n → n ≤ l → d ≤ l →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (P : Steps m H → Steps r H → Prop) (F g : Steps m H → Steps r H → V)
      (W : Fin d → V) (L : V → Prop), symbols (Function.uncurry P) (Function.uncurry F) ≤ 2^l →
      (∀ i, L (W i)) → (∀ p z, P p z → L (F p z)) →
      eps n ≤ pr (Function.uncurry P) → panel n (Thick B t (RBox l W)) P F →
      (∀ p, D r n (g p)) → (∀ p z, P p z → Thick B t (RBox l W) (F p z - g p z)) →
      ∃ (a : ℕ) (U : Fin a → V), a ≤ l^c ∧ (∀ i, L (U i)) ∧
        eps (c*n) ≤ pr (fun x : Steps m H × Steps r H =>
          P x.1 x.2 ∧ Thick B (l^c*t) (RBox (l^c) U) (F x.1 x.2))

lemma peel_zero (m : ℕ) : PeelAt m 0 1 := by
  intro n l d t hn hl hd H V _ _ _ _ B _ P F g W L _ hw _ hp _ hg hfit
  rw [pow_one,one_mul]
  refine ⟨d,W,hd,hw,hp.trans (Cube.pr_mono ?_)⟩
  rintro ⟨p,z⟩ h
  refine ⟨h,?_⟩
  have he : z = Fin.elim0 := Subsingleton.elim _ _
  subst z
  have hh := hfit p _ h
  rw [D_zero.mp (hg p),sub_zero] at hh
  exact hh.mono (Nat.le_mul_of_pos_left _ (by omega)) (fun _ h => h)

namespace Peel
def size (C l : ℕ) := (C*8+8)*l + (l+l+1+(8*l)^C+1)
def budget (C c l : ℕ) := size C l ^ c * (2+(8*l)^C)

lemma growth (C c : ℕ) : Growth (budget C c) := by
  have w := ((Growth.const 8).mul Growth.base).pow C
  have h := Growth.base
  have u := Growth.const 1
  have a : Growth (size C) := ((Growth.const (C*8+8)).mul h).add
    ((((h.add h).add u).add w).add u)
  exact (a.pow c).mul ((Growth.const 2).add w)

lemma lift {x y x' y' : V} {B : Balls V} {W : Fin d → V} {U : Fin j → V}
    (h : Thick B t (RBox l W) (x-y)) (h' : Thick B t (RBox l W) (x'-y'))
    (h₀ : Thick B ((8*l)^C*t) (RBox ((8*l)^C) U) x') :
    Thick B ((2+(8*l)^C)*t) (RBox (size C l) (Fin.append W U)) (x-(y-y')) := by
  have hh := thick_pair (thick_diff h h') h₀
  rw [show x-y-(x'-y')+x' = x-(y-y') by abel,
    show t+t+(8*l)^C*t = (2+(8*l)^C)*t by ring] at hh
  exact hh.mono le_rfl (fun _ h => h.mono (Nat.le_add_left _ _))

end Peel

theorem peel_step (hs : m+r = s) (h : CaptureAt s C) (ih : PeelAt (m+1) r c) :
    ∃ a : ℕ, 1 ≤ a ∧ PeelAt m (r+1) a := by
  obtain ⟨e,he⟩ := Peel.growth C c
  let J := C*8+8
  let a := c*J+e+1
  refine ⟨a,by unfold a; omega,?_⟩
  intro n l d t hn hl hd H V _ _ _ _ B hB P F g W L hsy hw hL hp hF hg hfit
  choose G hG using fun p => D_succ.mp (hg p)
  choose i hi using hG
  let R := fun (x : Steps m H × Steps r H) t => P x.1 (Fin.cons t x.2)
  obtain ⟨u,hu⟩ := Return.collide R (fun x v => i x.1 v)
    (hp.trans_eq (Completion.iso (turn m r H) _).symm)
  let T := fun (x : Steps m H × Steps r H) v => R x v ∧ R x u ∧ i x.1 v = i x.1 u
  let Q := fun p z => eps (8*n) ≤ pr (T (p,z))
  have hQ : eps (8*n) ≤ pr (Function.uncurry Q) := by
    have hh := Return.many T (by omega) hu
    rw [show 2*(2*(n+n)) = 8*n by omega] at hh
    exact hh
  let F₀ := fun p z => F p (Fin.cons u z)
  have h₀ : panel n (Thick B t (RBox l W)) (fun p z => P p (Fin.cons u z)) F₀ :=
    ⟨fun z => hF.1 _,fun p => (hF.2 p).slice u⟩
  have hsub (p z) (hz : Q p z) : P p (Fin.cons u z) := by
    obtain ⟨_,_,hh,_⟩ := Cube.pr_exists ((eps_pos _).trans_le hz)
    exact hh
  have hq : panel (8*n) (Thick B t (RBox (8*l) W)) Q F₀ :=
    h₀.mono (by omega) hsub (fun _ h => h.mono le_rfl (fun _ hh => hh.mono (by omega)))
  have hal : symbols (Function.uncurry Q) (Function.uncurry F₀) ≤ 2^(8*l) := by
    apply le_trans _ (hsy.trans (Nat.pow_le_pow_right (by decide) (show l ≤ 8*l by omega)))
    exact symbols_in fun x hx => ⟨(x.1,Fin.cons u x.2),hsub _ _ hx,rfl⟩
  obtain ⟨j,Y,hj,hY,hYpr⟩ := hq.capture h hs (by omega) (by omega) (by omega) hB hal hQ
  have hYL (i) : L (Y i) := by
    rcases hY i with ⟨⟨p,z⟩,hz,heq⟩|⟨v,heq⟩
    · rw [← heq]; exact hL p _ (hsub _ _ hz)
    · rw [← heq]; exact hw _
  let P' := fun (p : Steps (m+1) H) z => T (Fin.tail p,z) (p 0) ∧
    Thick B ((8*l)^C*t) (RBox ((8*l)^C) Y) (F₀ (Fin.tail p) z)
  let F' := fun (p : Steps (m+1) H) z => F (Fin.tail p) (Fin.cons (p 0) z)
  let g' := fun (p : Steps (m+1) H) =>
    (slice (g (Fin.tail p)) (p 0) - G (Fin.tail p) (i (Fin.tail p) (p 0))) -
    (slice (g (Fin.tail p)) u - G (Fin.tail p) (i (Fin.tail p) u))
  have hjn : J*n = C*(8*n) + 8*n := by unfold J; ring
  have hp' : eps (J*n) ≤ pr (Function.uncurry P') := by
    rw [hjn,← Completion.iso (push m r H)]
    refine join _ (fun x v => Function.uncurry P' (push m r H (x,v))) hYpr ?_
    rintro ⟨p,z⟩ ⟨hq',hy⟩
    apply hq'.trans (Cube.pr_mono ?_)
    intro v ht
    simpa only [push,Equiv.coe_fn_mk,Function.uncurry_apply_pair,P',Fin.tail_cons,Fin.cons_zero]
      using And.intro ht hy
  let l' := Peel.size C l
  let t' := (2+(8*l)^C)*t
  have hl' : J*n ≤ l' := (Nat.mul_le_mul_left J hl).trans (Nat.le_add_right _ _)
  have hl₀ : l+l+1+(8*l)^C+1 ≤ l' := Nat.le_add_left _ _
  have hF' : panel (J*n) (Thick B t' (RBox l' (Fin.append W Y))) P' F' := by
    apply hF.move.mono (by omega) (fun _ _ h => h.1.1)
    exact fun _ h => h.mono (Nat.le_mul_of_pos_left _ (by omega)) (fun _ hy =>
      (hy.left Y).mono (by omega))
  have hg' : ∀ p, D r (J*n) (g' p) := fun p =>
    ((hi (Fin.tail p) (p 0)).sub (hi (Fin.tail p) u)).mono (by omega)
  have hw' (p z) (hpz : P' p z) :
      Thick B t' (RBox l' (Fin.append W Y)) (F' p z - g' p z) := by
    obtain ⟨⟨ha,hb,heq⟩,hy⟩ := hpz
    change i (Fin.tail p) (p 0) = i (Fin.tail p) u at heq
    simp only [F',g',Pi.sub_apply,slice,heq,sub_sub_sub_cancel_right]
    exact Peel.lift (hfit _ _ ha) (hfit _ _ hb) hy
  have hal' : symbols (Function.uncurry P') (Function.uncurry F') ≤ 2^l' := by
    apply le_trans _ (hsy.trans (Nat.pow_le_pow_right (by decide) (show l ≤ l' by omega)))
    exact symbols_in fun x hx =>
      ⟨(Fin.tail x.1,Fin.cons (x.1 0) x.2),hx.1.1,rfl⟩
  have hlY (v) : L (Fin.append W Y v) := by
    induction v using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hw i
    | right i => rw [Fin.append_right]; exact hYL i
  obtain ⟨a',Z,hZ,hZL,hout⟩ := ih (by omega) hl' (by omega) B hB P' F' g' _ L hal' hlY
    (fun _ _ h => hL _ _ h.1.1) hp' hF' hg' hw'
  have hb : l'^c*(2+(8*l)^C) ≤ l^a :=
    (he l (by omega)).trans (Nat.pow_le_pow_right (by omega) (by unfold a; omega))
  have hwc : l'^c ≤ l^a :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2+(8*l)^C)).trans hb
  refine ⟨a',Z,hZ.trans hwc,hZL,?_⟩
  rw [← mul_assoc] at hout
  apply (eps_le (Nat.mul_le_mul_right n (show c*J ≤ a by unfold a; omega))).trans
  apply hout.trans
  rw [← Completion.iso (push m r H),← Completion.iso (turn m r H)]
  apply Cube.pr_mono
  rintro ⟨⟨p,z⟩,v⟩ hx
  simp only [push,turn,Equiv.coe_fn_mk,P',F',Fin.tail_cons,Fin.cons_zero] at hx ⊢
  refine ⟨hx.1.1.1,hx.2.mono ?_ (fun _ h => h.mono hwc)⟩
  unfold t'
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hb

#print axioms peel_step
end Cyclic.Orders.Coefficients
end
