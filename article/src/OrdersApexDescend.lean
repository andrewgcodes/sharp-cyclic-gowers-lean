import OrdersApexCommonDefs
import OrdersControlDescendList
import OrdersDescentNP

/-! Recover on the cover before choosing a section. The same offset
is used for the sum of the primitives and every dictionary entry.
The exceptional measure does not increase on that section. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical
set_option autoImplicit false

theorem common_from_cover {e k a b : ℕ} {h : a ≤ a*(k-1)}
    (_he : 1 ≤ e) (_hk : e+1 < k)
    (hp : CommonCover e k a b h) (hl : Common (e-1) k (a*(k-1)) b) :
    Common e k a b := by
  obtain ⟨A,hA,H⟩ := hp
  obtain ⟨B,hB,I⟩ := hl
  obtain ⟨D,hD,hd⟩ := NP.descend (k-1) b
  obtain ⟨E,hE,he⟩ := Dict.descend (e-1) b
  let C := A*B*(2*D+E)
  have hBC : A*B ≤ C := Nat.le_mul_of_pos_right _ (by omega)
  have hAC : A ≤ C := (Nat.le_mul_of_pos_right A hB).trans hBC
  refine ⟨C,hA.trans hAC,?_⟩
  intro L hL
  let n := L^A
  let m := n^B
  have hLn : L ≤ n := Nat.le_self_pow (by omega) _
  have hn := hL.trans hLn
  have hnm : n ≤ m := Nat.le_self_pow (by omega) _
  have hm := hn.trans hnm
  have hpow : L^C = m^(2*D+E) := by
    rw [show C = A*B*(2*D+E) from rfl,pow_mul L (A*B),pow_mul L A B]
  have hpair : (m+m)^D ≤ L^C := by
    rw [hpow]
    refine (Nat.pow_le_pow_left (by rw [sq,← mul_two]; exact Nat.mul_le_mul_left m hm :
      m+m ≤ m^2) D).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hlist : m^E ≤ L^C := by
    rw [hpow]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  obtain ⟨P,hP⟩ := H L hL
  obtain ⟨Q,hQ⟩ := I n hn
  refine ⟨max P Q,?_⟩
  intro p _ hp η hη hsmall U hU g hg
  have hη₀ := (eps_pos L).le.trans hη
  have hη₁ : η ≤ A*η := le_mul_of_one_le_left hη₀ (by exact_mod_cast hA)
  have hη₂ : (A:ℝ)*η ≤ C*η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAC) hη₀
  have hη₃ : (B:ℝ)*(A*η) ≤ C*η := by
    rw [← mul_assoc,mul_comm (B:ℝ),← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBC) hη₀
  obtain ⟨Z,hZ,J,hJ,hbad⟩ :=
    hP (le_of_max_le_left hp) hη (hη₂.trans hsmall) hU g hg
  obtain ⟨W,hW,F,hF,hfail⟩ := hQ (le_of_max_le_right hp)
    ((eps_le hLn).trans (hη.trans hη₁)) (hη₃.trans hsmall) hJ _ hbad
  let valid := fun y : Domain p (a*(k-1)) b =>
    N (e-1) m F {y} (((g ∘ project p b h - Z) y) - W y)
  obtain ⟨v,hv,hv'⟩ := fix_section h valid
  let f := fun x : Domain p a b => (Z + W) (sectionAt v x)
  have hf : NP (k-1) (L^C) f :=
    (hd (N := p^a) (L := m+m) (by omega) v ((hZ.mono hnm).add hW)).mono hpair
  obtain ⟨T,hT,hpull⟩ := he (n := p^a) (L := m) hm v hF
  have ht : Dict e (L^C) T := ⟨hT.1.trans hlist,fun t hmem =>
    ((hT.2 t hmem).degree (Nat.sub_le _ _)).mono hlist⟩
  refine ⟨f,hf,T,ht,?_⟩
  have hgood (x : Domain p a b) (hx : valid (sectionAt v x)) :
      N e (L^C) T {x} (g x - f x) := by
    have hpull' := hpull x _ hx
    have heq : (g ∘ project p b h - Z) (sectionAt v x) - W (sectionAt v x) = g x - f x := by
      rw [Pi.sub_apply,Function.comp_apply,project_section h hv,sub_sub]
      rfl
    rw [heq] at hpull'
    exact hpull'.weaken (Nat.sub_le _ _) hlist (Subset.refl _) (Subset.refl _)
  rw [Cube.pr_not] at hfail ⊢
  exact (sub_le_sub_left (hv'.trans (Cube.pr_mono hgood)) 1).trans (hfail.trans hη₃)

#print axioms common_from_cover
end Cyclic.Orders.Agreement
end
