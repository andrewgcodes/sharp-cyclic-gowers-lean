import OrdersReturnLines
import OrdersOrderedBasic

/-! At each stage the original labels agree modulo W with a suffix error.
A collision freezes the next coordinate, so the rank bound in one fewer
variable pays for the entire frozen slice, including the previous prefix. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered Module
variable {C : ℕ}

lemma RankAt.bi (h : RankAt s C) (hs : m+r = s) (hn : 2 ≤ n)
    (P : Steps m H → Steps r H → Prop) (F : Steps m H → Steps r H → V)
    (hd : eps n ≤ pr (Function.uncurry P)) (hF : Both n P F) :
    ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ C*n^s ∧
      eps (C*n) ≤ pr (fun a : Steps m H × Steps r H => P a.1 a.2 ∧ F a.1 a.2 ∈ W) := by
  subst s
  let e := (Fin.appendEquiv (α := H) m r).symm
  obtain ⟨W,hW,hr,hp⟩ := h hn (Function.uncurry P ∘ e) (Function.uncurry F ∘ e)
    (hd.trans_eq (Completion.iso e _).symm) hF.flat
  exact ⟨W,hW,hr,hp.trans_eq (Completion.iso e
    (fun a => P a.1 a.2 ∧ F a.1 a.2 ∈ W))⟩

def turn (m r : ℕ) (H : Type) :
    (Steps m H × Steps r H) × H ≃ Steps m H × Steps (r+1) H where
  toFun a := (a.1.1,Fin.cons a.2 a.1.2)
  invFun b := ((b.1,Fin.tail b.2),b.2 0)
  left_inv := by intro a; simp
  right_inv := by intro a; simp

def push (m r : ℕ) (H : Type) :
    (Steps m H × Steps r H) × H ≃ Steps (m+1) H × Steps r H where
  toFun a := (Fin.cons a.2 a.1.1,a.1.2)
  invFun b := ((Fin.tail b.1,b.2),b.1 0)
  left_inv := by intro a; simp
  right_inv := by intro a; simp

lemma finrank_sup (W Y : Submodule ℚ V) [Module.Finite ℚ W] [Module.Finite ℚ Y] :
    finrank ℚ (W ⊔ Y : Submodule ℚ V) ≤ finrank ℚ W + finrank ℚ Y := by
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq W Y)

def Pay (s m r c : ℕ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℚ V]
    (P : Steps m H → Steps r H → Prop) (F g : Steps m H → Steps r H → V)
    (W : Submodule ℚ V) [Module.Finite ℚ W],
    eps n ≤ pr (Function.uncurry P) → Both n P F → (∀ p, D r n (g p)) →
    (∀ p z, P p z → F p z - g p z ∈ W) →
    ∃ Y : Submodule ℚ V, Module.Finite ℚ Y ∧ finrank ℚ Y ≤ finrank ℚ W + c*n^s ∧
      eps (c*n) ≤ pr (fun a : Steps m H × Steps r H => P a.1 a.2 ∧ F a.1 a.2 ∈ Y)

lemma no_tags (s m : ℕ) : Pay s m 0 1 := by
  intro n hn H V _ _ _ _ P F g W _ hp _hF hg hw
  refine ⟨W,inferInstance,Nat.le_add_right _ _,?_⟩
  rw [one_mul]
  apply hp.trans (pr_mono ?_)
  rintro ⟨p,z⟩ h
  refine ⟨h,?_⟩
  have hz : z = Fin.elim0 := Subsingleton.elim _ _
  subst z
  simpa only [D_zero.mp (hg p),sub_zero] using hw p _ h

def fee (s C c : ℕ) := C*8^s + c*(C*8+8)^s + c*(C*8+8)

lemma peel {c : ℕ} (hs : m+r = s) (h : RankAt s C)
    (ih : Pay s (m+1) r c) : Pay s m (r+1) (fee s C c) := by
  intro n hn H V _ _ _ _ P F g W _ hp hF hg hw
  choose L hL using fun p => D_succ.mp (hg p)
  choose i hi using hL
  let R := fun (a : Steps m H × Steps r H) t => P a.1 (Fin.cons t a.2)
  obtain ⟨t₀,ht⟩ := collide R (fun a t => i a.1 t) (hp.trans_eq
    (Completion.iso (turn m r H) _).symm)
  let T := fun (a : Steps m H × Steps r H) t =>
    R a t ∧ R a t₀ ∧ i a.1 t = i a.1 t₀
  let Q := fun p z => eps (8*n) ≤ pr (T (p,z))
  have hQ : eps (8*n) ≤ pr (Function.uncurry Q) := by
    have hm := many T (by omega) ht
    rw [show 2*(2*(n+n)) = 8*n by omega] at hm
    exact hm
  let F₀ := fun p z => F p (Fin.cons t₀ z)
  have h₀ : Both n (fun p z => P p (Fin.cons t₀ z)) F₀ :=
    ⟨fun z => hF.1 _,fun p => (hF.2 p).slice t₀⟩
  have hq : Both (8*n) Q F₀ := by
    refine h₀.restrict (by omega) ?_
    intro p z hz
    obtain ⟨_,_,ha,_⟩ := pr_exists ((eps_pos _).trans_le hz)
    exact ha
  obtain ⟨Y,hY,hd,hpY⟩ := h.bi hs (by omega) Q F₀ hQ hq
  let J := C*8+8
  let P' := fun (p : Steps (m+1) H) z =>
    T (Fin.tail p,z) (p 0) ∧ F₀ (Fin.tail p) z ∈ Y
  let F' := fun (p : Steps (m+1) H) z => F (Fin.tail p) (Fin.cons (p 0) z)
  let g' := fun (p : Steps (m+1) H) =>
    (slice (g (Fin.tail p)) (p 0) - L (Fin.tail p) (i (Fin.tail p) (p 0))) -
    (slice (g (Fin.tail p)) t₀ - L (Fin.tail p) (i (Fin.tail p) t₀))
  have hj : J*n = C*(8*n) + 8*n := by unfold J; rw [add_mul,mul_assoc]
  have hp' : eps (J*n) ≤ pr (Function.uncurry P') := by
    rw [hj,← Completion.iso (push m r H)]
    refine join _ (fun a t => Function.uncurry P' (push m r H (a,t))) hpY ?_
    rintro ⟨p,z⟩ ⟨hq',hy⟩
    apply hq'.trans (pr_mono ?_)
    intro t ht'
    simpa only [push,Equiv.coe_fn_mk,Function.uncurry_apply_pair,P',Fin.tail_cons,Fin.cons_zero]
      using And.intro ht' hy
  have hF' : Both (J*n) P' F' :=
    hF.move.restrict (by omega) (fun _ _ hp' => hp'.1.1)
  have hg' : ∀ p, D r (J*n) (g' p) := fun p =>
    ((hi (Fin.tail p) (p 0)).sub (hi (Fin.tail p) t₀)).mono (by omega)
  have hw' : ∀ p z, P' p z → F' p z - g' p z ∈ (W ⊔ Y : Submodule ℚ V) := by
    intro p z hpz
    obtain ⟨⟨ha,hb,he⟩,hy⟩ := hpz
    have h₁ := hw (Fin.tail p) (Fin.cons (p 0) z) ha
    have h₂ := hw (Fin.tail p) (Fin.cons t₀ z) hb
    change i (Fin.tail p) (p 0) = i (Fin.tail p) t₀ at he
    simp only [F',g',Pi.sub_apply,slice,he]
    have h₃ := Submodule.add_mem (W ⊔ Y : Submodule ℚ V)
      (Submodule.mem_sup_left (W.sub_mem h₁ h₂)) (Submodule.mem_sup_right hy)
    unfold F₀ at h₃
    convert h₃ using 1
    abel
  obtain ⟨Z,hZ,hz,hpZ⟩ := ih (by omega) P' F' g' (W ⊔ Y) hp' hF' hg' hw'
  refine ⟨Z,hZ,?_,?_⟩
  · have hd' := (finrank_sup W Y).trans (Nat.add_le_add_left hd _)
    refine hz.trans ((Nat.add_le_add_right hd' _).trans ?_)
    unfold fee J
    rw [mul_pow,mul_pow]; simp only [add_mul,mul_assoc]
    omega
  · refine (eps_le (show c*(J*n) ≤ fee s C c * n by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right n (Nat.le_add_left _ _))).trans (hpZ.trans ?_)
    rw [← Completion.iso (push m r H),← Completion.iso (turn m r H)]
    apply pr_mono
    rintro ⟨⟨p,z⟩,t⟩ hx
    simp only [push,turn,Equiv.coe_fn_mk,P',F',Fin.tail_cons,Fin.cons_zero] at hx ⊢
    exact ⟨hx.1.1.1,hx.2⟩

lemma pay_all (s C : ℕ) (h : RankAt s C) (r : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ m, m+r = s+1 → Pay s m r c := by
  induction r with
  | zero => exact ⟨1,le_rfl,fun m _ => no_tags s m⟩
  | succ r ih =>
    obtain ⟨c,hc,ih'⟩ := ih
    refine ⟨fee s C c,?_,fun m hm => peel (by omega) h (ih' (m+1) (by omega))⟩
    unfold fee
    have : 0 < c := hc
    change 0 < _
    positivity

theorem remove (h : Rank s) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
      [Fintype H] [AddCommGroup V] [Module ℚ V]
      (P : Steps (s+1) H → Prop) (F g : Steps (s+1) H → V)
      (W : Submodule ℚ V) [Module.Finite ℚ W],
      eps n ≤ pr P → Lines n P F → D (s+1) n g → (∀ x, P x → F x - g x ∈ W) →
      ∃ Y : Submodule ℚ V, Module.Finite ℚ Y ∧ finrank ℚ Y ≤ finrank ℚ W + c*n^s ∧
        eps (c*n) ≤ pr (fun a => P a ∧ F a ∈ Y) := by
  obtain ⟨C,_,h⟩ := h
  obtain ⟨c,hc,hp⟩ := pay_all s C h (s+1)
  refine ⟨c,hc,?_⟩
  intro n hn H V _ _ _ _ P F g W _ hd hl he hw
  have pad (Q : Steps (s+1) H → Prop) :
      pr (fun a : Steps 0 H × Steps (s+1) H => Q a.2) = pr Q := by
    rw [pr_pair (fun (_ : Steps 0 H) z => Q z),Law.avg_const]
  obtain ⟨Y,hY,hy,hm⟩ := hp 0 (by omega) hn (fun _ => P) (fun _ => F)
    (fun _ => g) W (hd.trans_eq (pad P).symm) ⟨fun _ i => Fin.elim0 i,fun _ => hl⟩
      (fun _ => he) (fun _ => hw)
  exact ⟨Y,hY,hy,hm.trans_eq (pad (fun a => P a ∧ F a ∈ Y))⟩

#print axioms peel
#print axioms remove
end Cyclic.Orders.Return
end
