import OrdersCoefficientsCompression

/-! Ordered errors with a final metric residual. A tag and a pointwise
residual can always be separated without changing the tag count. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V]
variable {n m l j r : ℕ} {B : Balls V}

lemma unpack {E : V → Prop} {F : Row r H V} (h : PrefixErr r l E F) :
    ∃ G, D r l G ∧ ∀ p, E (F p - G p) := by
  induction r with
  | zero =>
    refine ⟨0,D.zero,?_⟩
    intro p
    have hp : p = Fin.elim0 := Subsingleton.elim _ _
    rw [hp,Pi.zero_apply,sub_zero]
    exact h
  | succ r ih =>
    obtain ⟨P,hP⟩ := h
    choose i hi using hP
    choose G hg he using fun t => ih (hi t)
    refine ⟨glue (fun t => P (i t)+G t),D_succ.mpr ⟨P,?_⟩,?_⟩
    · intro t
      exact ⟨i t,by rw [slice_glue,add_sub_cancel_left]; exact hg t⟩
    · intro p
      have h := he (p 0) (Fin.tail p)
      simpa only [slice,glue,Pi.sub_apply,Pi.add_apply,Fin.cons_self_tail,sub_add_eq_sub_sub] using h

lemma repack {E : V → Prop} {F G : Row r H V} (h : D r l G)
    (he : ∀ p, E (F p - G p)) : PrefixErr r l E F := by
  induction r with
  | zero =>
    have ha := he Fin.elim0
    rw [D_zero.mp h,sub_zero] at ha
    exact ha
  | succ r ih =>
    obtain ⟨P,hp⟩ := D_succ.mp h
    refine ⟨P,fun t => ?_⟩
    obtain ⟨i,hi⟩ := hp t
    refine ⟨i,ih hi ?_⟩
    intro p
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
    exact he (Fin.cons t p)

def tag (B : Balls V) (r n : ℕ) (F : Row r H V) := PrefixErr r n (B.near n) F

lemma tag_bounds (B : Balls V) (r : ℕ) : Bounds (tag (H := H) B r) where
  zero _ := PrefixErr.zero (B.zero _)
  mono := by
    intro i j f hf h
    obtain ⟨g,hg,he⟩ := unpack hf
    exact repack (hg.mono h) fun p => B.mono h (he p)
  add := by
    intro i j f g hf hg
    exact PrefixErr.combine hf hg le_rfl (· + ·) (by intro a b c d; dsimp only; abel)
      (fun _ _ hx hy => B.triangle hx hy)
  sub := by
    intro i j f g hf hg
    exact PrefixErr.combine hf hg le_rfl (· - ·) (by intro a b c d; dsimp only; abel)
      (fun _ _ hx hy => B.minus hx hy)

variable [AddCommGroup H]
def chain (B : Balls V) (r n : ℕ) (F : Row r H V) :=
  PrefixOK r n (fun _ => True) (B.near n) F

lemma chain_bounds (B : Balls V) (r : ℕ) : Bounds (chain (H := H) B r) where
  zero _ := PrefixOK.zero trivial (B.zero _)
  mono := by
    intro i j f hf h
    exact PrefixOK.combine hf (PrefixOK.zero (l := 0) (R := fun _ : V => True)
      (E := B.near 0) trivial (B.zero 0)) h (fun a _ => a) (by intro a b c d; rfl)
        (fun _ _ _ _ => trivial) (fun _ _ ha _ => B.mono h ha)
  add := by
    intro i j f g hf hg
    exact PrefixOK.combine hf hg le_rfl (· + ·) (by intro a b c d; dsimp only; abel)
      (fun _ _ _ _ => trivial) (fun _ _ hx hy => B.triangle hx hy)
  sub := by
    intro i j f g hf hg
    exact PrefixOK.combine hf hg le_rfl (· - ·) (by intro a b c d; dsimp only; abel)
      (fun _ _ _ _ => trivial) (fun _ _ hx hy => B.minus hx hy)

lemma chain_succ {F : Row (r+1) H V} : chain B (r+1) n F ↔
    (∀ t, chain B r n (slice F t)) ∧
      ∃ P : Ordered.Idx n → Row r H V, (∀ i, chain B r n (P i)) ∧
      ∀ t u, ∃ i, tag B r n (slice F t + slice F u - slice F (t+u) - P i) := Iff.rfl

variable [Fintype H]

theorem vanish {F : Row r H V} (hF : chain B r n F) (hn : 1 ≤ n)
    (h : eps n ≤ pr (fun z => B.near n (F z))) : tag B r (vanishCost r*n) F := by
  induction r generalizing n with
  | zero =>
    obtain ⟨z,hz⟩ := Cube.pr_exists ((eps_pos _).trans_le h)
    have he : z = Fin.elim0 := Subsingleton.elim _ _
    rw [he] at hz
    simpa only [vanishCost,one_mul] using
      (show tag B 0 n F from hz)
  | succ r ih =>
    rw [← pr_cons] at h
    let j := (2*vanishCost r + 2)*n
    have hj : j = vanishCost r * (2*n) + 2*n := by unfold j; ring
    have hh : eps j ≤ pr (fun t => tag B r j (slice F t)) := by
      refine (eps_le (show 2*n ≤ j by omega)).trans
        ((prune_both hn h).trans (Cube.pr_mono ?_))
      intro t ht
      apply (tag_bounds B r).mono _ (Nat.le.intro (k := 2*n) hj.symm)
      refine ih ((chain_bounds B r).mono ((chain_succ.mp hF).1 t) (by omega : n ≤ 2*n))
        (by omega) (ht.trans (Cube.pr_mono ?_))
      exact fun _ hv => B.mono (by omega) hv
    obtain ⟨_,P,_,hp⟩ := chain_succ.mp
      ((chain_bounds B (r+1)).mono hF (show n ≤ j by omega))
    rw [vanishCost,mul_assoc]
    exact (tag_bounds B r).atom (by omega) (slice F) P hp hh

theorem extend {S : H → Prop} {F : H → Row r H V} (hn : 1 ≤ n)
    (hF : ∀ t, S t → chain B r n (F t)) (h : eps n ≤ pr (quad (tag B r n) S F)) :
    ∃ G : Row (r+1) H V, chain B (r+1) (extendCost*n) G ∧
      eps (extendCost*n) ≤ pr (fun t => S t ∧ slice G t = F t) ∧
      ∀ t, ∃ p q a, S p ∧ S q ∧ S a ∧ slice G t = F p - F q + F a := by
  obtain ⟨G,hg,hp,ha,hc⟩ := (chain_bounds B r).extend (tag_bounds B r) hn S F hF
    ((tag_bounds B r).episodes S F h)
  exact ⟨glue G,chain_succ.mpr (by simp only [slice_glue]; exact ⟨hg,hp⟩),
    by simp only [slice_glue]; exact ha,by simp only [slice_glue]; exact hc⟩

#print axioms vanish
#print axioms extend
end Cyclic.Orders.Coefficients
end
