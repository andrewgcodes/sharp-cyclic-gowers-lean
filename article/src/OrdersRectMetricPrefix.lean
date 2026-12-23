import OrdersRectMetricCommon
import OrdersRectPrefix

/-! Keep the dimensions, coefficient heights and costs in a separate
budget from the tag and density exponent during prefix collisions. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Records Coefficients Partners
open Cube (pr pr_mono pr_partial)
open scoped Classical
set_option autoImplicit false

variable {H I J X V Z W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup H] {d n m r L t : ℕ}

lemma code_mono {T : Tab m r H (Q d)} {a b : ℕ} (h : Coefficients.Code m r n L T)
    (hn : n ≤ a) (hl : L ≤ b) : Coefficients.Code m r a b T :=
  ⟨h.1.mono hn,fun p => (h.2.1 p).mono hn hl,fun p y z => (h.2.2 p y z).bits_mono hl⟩

lemma sweep_code (q : Fin m → H) {T : Tab m r H (Q d)} (hL : 2 ≤ L)
    (hT : Coefficients.Code m r n L T) : Coefficients.Code m r (2^m*n) (3^m*L) (sweep q T) := by
  induction m generalizing n L with
  | zero => simpa only [sweep,pow_zero,one_mul] using hT
  | succ m ih =>
    have hs (a : H) : Coefficients.Code m r (n+n) (3*L) (slice T a - slice T (q 0)) := by
      refine ⟨(hT.1.slice _).sub (hT.1.slice _),fun p => ?_,fun p x z => ?_⟩
      · exact ((hT.2.1 (Fin.cons a p)).sub (hT.2.1 (Fin.cons (q 0) p))).mono le_rfl (by omega)
      · exact (small_sub (hT.2.2 (Fin.cons a p) x z)
          (hT.2.2 (Fin.cons (q 0) p) x z)).bits_mono (by omega)
    refine ⟨sweep_B q hT.1,?_,?_⟩
    · intro p
      rw [pow_succ,mul_assoc,pow_succ,mul_assoc,two_mul]
      exact (ih (Fin.tail q) (by omega) (hs (p 0))).2.1 (Fin.tail p)
    · intro p x z
      rw [pow_succ,mul_assoc]
      exact (ih (Fin.tail q) (by omega) (hs (p 0))).2.2 (Fin.tail p) x z

variable [Fintype H] [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

lemma code_difference {T : Tab m r H (Q d)} (hT : Coefficients.Code m r n L T) (hL : 2 ≤ L)
    (P : X → Prop) (hP : eps n ≤ pr P) (C : X → Q d →ₗ[ℚ] Z)
    (hC : ∀ x, P x → E m r n (fun p y z => C x (T p y z))) :
    ∃ G : Tab m r H (Q d), Coefficients.Code m r (2^m*n) (3^m*L) G ∧ E m r 0 (T-G) ∧
      eps (2^m*n) ≤ pr (fun w : (Fin m → H) × X =>
        P w.2 ∧ BottomErr r (2^m*n) (fun y z => C w.2 (G w.1 y z))) := by
  let R (x : X) (p : (Fin m → H) × (Fin m → H)) := P x ∧
    BottomErr r (2^m*n) (fun y z => C x (sweep p.1 T p.2 y z))
  have hr (x : X) (hx : P x) : eps (loss m * n) ≤ pr (R x) := by
    refine (sweep_mass (hC x hx)).trans (pr_mono ?_)
    intro p hp
    rw [sweep_map p.1 (C x) T] at hp
    exact ⟨hx,hp⟩
  have he : n + loss m*n = 2^m*n := by
    have h : 1 + loss m = 2^m := by
      have : 0 < (2:ℕ)^m := by positivity
      unfold loss
      omega
    rw [←h,add_mul,one_mul]
  have h := (mul_le_mul_of_nonneg_right hP (Select.eps_pos _).le).trans (pr_partial P R hr)
  rw [Select.eps_mul,he] at h
  let e : (Fin m → H) × (Fin m → H) × X ≃ X × (Fin m → H) × (Fin m → H) :=
    (Equiv.prodAssoc ..).symm.trans (Equiv.prodComm ..)
  rw [← reparam e (fun z => R z.1 z.2)] at h
  obtain ⟨q,hq⟩ := choose_fibre h
  exact ⟨sweep q T,sweep_code q hL hT,discard q T,hq⟩

theorem restore {C : Balls V} (hC : Short.Lift.Stable C) (t : ℕ) (a : Tests X I J (Q d) Z W)
    (F : Tab m r H (Q d)) (hF : Coefficients.Code m r n L F)
    (hn : 1 ≤ n) (hL : 2 ≤ L) (hd : d ≤ L) (P : X → Prop)
    (hp : eps n ≤ pr (fun w : (Fin m → H) × X =>
      P w.2 ∧ BottomErr r n (fun y z => a.stack w.2 (F w.1 y z)))) :
    ∃ G : Tab m r H (Q d), Coefficients.Code m r (7*rowTags (2*n)) (L+L+1) G ∧
      E m r (rowTags (2*n)) (G-F) ∧ eps (2*n + fee*(2*n)) ≤ pr (fun w : (Fin m → H) × X =>
        P w.2 ∧ Hit C t L (2*n) a (G w.1) w.2) := by
  let Q' := fun p x => P x ∧ BottomErr r n (fun y z => a.stack x (F p y z))
  let R := fun p => eps (2*n) ≤ pr (Q' p)
  have hR := prune_both (P := fun w : (Fin m → H) × X => Q' w.1 w.2) (l := n) hn hp
  have hg (p : Fin m → H) : ∃ G : H → Row r H (Q d),
      RowOK r (rowTags (2*n)) (L+L+1) G ∧ BottomErr r (fee*(2*n)) (G-F p) ∧
      (R p → eps (fee*(2*n)) ≤ pr (fun x => P x ∧ Hit C t L (2*n) a G x)) := by
    have hb := (code_row hF p).mono (by omega : n ≤ 2*n) le_rfl
    by_cases h : R p
    · obtain ⟨G,hg,he,hg'⟩ := common hC t a hb (by omega) hL hd (P := Q' p) h
        (fun _ hx => hx.2.mono (by omega))
      exact ⟨G,hg,he,fun _ => hg'.trans (pr_mono fun _ hx => ⟨hx.1.1,hx.2⟩)⟩
    · exact ⟨F p,hb.mono (Nat.le_add_right _ _) (by omega),
        by rw [sub_self]; exact BottomErr.zero,fun hh => (h hh).elim⟩
  choose G hg he hg' using hg
  have hm : n ≤ rowTags (2*n) := by unfold rowTags; omega
  have hm' : fee*(2*n) ≤ rowTags (2*n) := by unfold rowTags; omega
  obtain ⟨hb,he'⟩ := B.replace_bottom (G := G)
    (hF.1.mono hm) (fun p => (hg p).base) (fun p => (he p).mono hm')
  refine ⟨G,⟨hb,fun p => (hg p).short.mono (by omega) le_rfl,fun p => (hg p).small⟩,he',?_⟩
  rw [← Select.eps_mul]
  exact (mul_le_mul_of_nonneg_right hR (Select.eps_pos _).le).trans
    (pr_partial R (fun p x => P x ∧ Hit C t L (2*n) a (G p) x) hg')

#print axioms sweep_code
#print axioms restore
end Cyclic.Orders.Rect.Metric
end
