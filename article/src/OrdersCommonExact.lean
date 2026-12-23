import OrdersCommonDefs
import OrdersShortAgreementN

/-! The common-list theorem at fixed accuracy implies pointwise
recovery in the matching degree. The propagated identity is the
original one, so there is no need to propagate an exceptional set. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

lemma dyadic_small (C : ℕ) {m : ℕ} (hm : C+1 ≤ m) :
    (C:ℝ)*eps m ≤ 1/2 := by
  have hs : 2*C ≤ (2:ℕ)^m := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
  have ht : 2*(C:ℝ) ≤ 2^m := by exact_mod_cast hs
  rw [eps,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

variable {H : Type} [AddCommGroup H] {e k a b L : ℕ}

lemma NP.at_point {f : H → ℝ} (hf : NP e L f) (F : Finset (H → ℝ))
    (h : f ∈ F) (x : H) : N e L F {x} (f x) := by
  by_cases he : 1 ≤ e
  · exact N.term h ((Span.atom (mem_singleton_self x)).mono he)
  obtain ⟨d,_,G,hs,_,g,_,_,P,_,hp⟩ := hf
  have hh : g x = g 0 := by
    funext i
    have := G.degree i
    have := G.positive i
    omega
  have heq : f x = f 0 := by rw [hp,hp,hh]
  rw [heq]
  exact N.term h Span.nil

lemma three_dict {F J : Finset (H → ℝ)} {f : H → ℝ}
    (h : Dict e L F) (h' : Dict e L J) (hf : NP e L f) {m : ℕ}
    (hm : L+L+1 ≤ m) : Dict e m (insert f (F ∪ J)) := by
  refine ⟨(card_insert_le _ _).trans (le_trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add h.1 h'.1)) 1) hm),?_⟩
  intro g hg
  apply NP.mono (L := L) _ (by omega)
  rcases mem_insert.mp hg with rfl|hg
  · exact hf
  exact (mem_union.mp hg).elim (h.2 _) (h'.2 _)

theorem exact_of_propagation (e a b : ℕ) (hc : Common e (e+1) a b)
    (hp : Propagation e (e+1)) : Exact e a b := by
  obtain ⟨C,hC,H⟩ := hc
  obtain ⟨c,hc,P⟩ := hp
  refine ⟨(C+1)*(C+2)*c,Nat.succ_le_of_lt (by positivity),?_⟩
  intro L hL
  let l := L^(C+1)
  let m := l^(C+2)
  have hl : L ≤ l := Nat.le_self_pow (by positivity) _
  have hl' : 2 ≤ l := hL.trans hl
  have ht : l ≤ l^C := Nat.le_self_pow (by omega) _
  have hm : l^C+l^C+1 ≤ m := by
    have hl2 := Nat.pow_le_pow_left hl' 2
    have : 0 < l^C := by positivity
    unfold m
    rw [pow_add]
    nlinarith
  have h2 : 2 ≤ m := by omega
  obtain ⟨Q,hQ⟩ := H l hl'
  obtain ⟨R,hR⟩ := P m h2
  refine ⟨max Q R,?_⟩
  intro p _ hlarge F hf g hg
  have hsmall := dyadic_small C (m := l) ((show C+1 < 2^(C+1) from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left hL (C+1)))
  have herr : Cube.pr (fun x : Params (e+1) (Domain p a b) => ¬Good e l F g x) ≤ eps l := by
    rw [Cube.pr_not]
    have ha (x : Params (e+1) (Domain p a b)) : Good e l F g x := (hg x).mono hl
    have h1 := Cube.pr_mono (P := fun _ : Params (e+1) (Domain p a b) => True) (fun x _ => ha x)
    rw [Cube.pr_true] at h1
    exact (sub_nonpos.mpr h1).trans (eps_pos l).le
  obtain ⟨f,hw,J,hJ,herr'⟩ := hQ ((le_max_left _ _).trans hlarge) le_rfl
    (by linarith only [hsmall]) (hf.mono hl) g herr
  rw [Cube.pr_not] at herr'
  have hD : Dict e m (insert f (F ∪ J)) := by
    convert! three_dict (hf.mono (hl.trans ht)) hJ hw hm using 1
    ext x
    simp
  obtain ⟨S,hS,hD',prop⟩ := hR (a := a) ((le_max_right _ _).trans hlarge) hD
  rw [pow_mul,pow_mul]
  refine ⟨S,hD',?_⟩
  have hkill (x : Domain p a b) : p^a • x = 0 := by
    ext i
    simp [nsmul_eq_mul]
  have hgood (x : Params (e+1) (Domain p a b)) :
      Good e m (insert f (F ∪ J)) g x :=
    (hg x).weaken le_rfl (by omega) (Subset.trans subset_union_left (subset_insert _ _))
      (Subset.refl _)
  have hpr : eps m ≤ Cube.pr (fun x => N e m (insert f (F ∪ J)) {x} (g x)) := by
    apply le_trans _ (Cube.pr_mono (P := fun x => N e (l^C) J {x} (g x-f x)) ?_)
    · have hh := eps_le (show 1 ≤ m by omega)
      have hx : eps 1 = 1/2 := by norm_num [eps]
      linarith only [hh,hx,hsmall,herr']
    · intro x hx
      have hn := hx.weaken le_rfl le_rfl (Subset.trans subset_union_right
        (subset_insert f (F ∪ J))) (Subset.refl _)
      have hb := hn.add (hw.at_point _ (mem_insert_self _ _) x)
      rw [sub_add_cancel] at hb
      exact hb.mono (by omega)
  simpa [args] using prop hkill {AddMonoidHom.id _} ∅ (by simp;omega)
    (by simp) g hgood (by simpa [args] using hpr)

#print axioms exact_of_propagation
end Cyclic.Orders.Agreement
end
