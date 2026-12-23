import OrdersDescentExactFourScale
import OrdersDescentExactFourColor

/-! Keep one joint defect tag and a coarse color in each auxiliary
coordinate. The visible grid fixes the first coordinates. The other
coordinates are then fixed, successively, by integrality. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Finset
open Nil (integral integral_zero)
open Guard
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {B W : ℝ} (P : Projection γ χ u q B W M)
variable [NeZero p] {Z : ZMod p → Vec m} {E : Finset (ZMod p)}

def color (X : Bundle m u q) : Color u q :=
  (tint ∘ aux X, tint ∘ X.2.1, tint ∘ X.2.2)

abbrev Label (Z : ZMod p → Vec m) (u q : ℕ) := Index Z × Color u q

def Match (E : Finset (ZMod p)) (i : Label Z u q) (x : ZMod p)
    (X : Bundle m u q) : Prop := proposed E i.1 x (vis X) ∧ i.2 = color X

def patch (Z : ZMod p → Vec m) (n : ℕ) (E : Finset (ZMod p)) (i : Label Z u q) :
    Set (Vec (dim m u q)) :=
  {v | ∃ x X, Target P Z n x X ∧ Match E i x X ∧ v = encode P.R P.dual X}

variable {P}

lemma match_prob (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) (hz : Lifts n Z)
    (he : eps n ≤ Cube.pr (· ∈ E)) {x X} (h : Target P Z n x X) :
    eps (100*n) ≤ Cube.pr (fun i : Label Z u q => Match E i x X) := by
  refine (eps_le (show 11*n + 18*n ≤ 100*n by omega)).trans ?_
  rw [eps_sum]
  refine (mul_le_mul_of_nonneg_right (propose (by omega) hz he h.choice)
    (eps_pos _).le).trans (Cube.pr_partial _ (fun i j => Match E (i,j) x X) ?_)
  intro i hi
  exact hit_finite (color_size hu hq) ⟨color X,hi,rfl⟩

lemma match_close {i : Label Z u q} {x y} {X Y : Bundle m u q}
    (hx : Match E i x X) (hy : Match E i y Y)
    (hs : Short X 2) (ht : Short Y 2) : Short (Y-X) (1/8) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show color Y = color X from hy.2.symm.trans hx.2)
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  have he : aux (Y-X) = aux Y - aux X := by
    simp only [aux,Prod.fst_sub,map_sub,Prod.snd_sub]
  rw [Short,he]
  exact ⟨tint_norm ht.1 hs.1 h₁, tint_norm ht.2.1 hs.2.1 h₂,tint_norm ht.2.2 hs.2.2 h₃⟩

lemma Short.sub_small {X Y : Bundle m u q} (hx : Short X (1/8)) (hy : ‖Y‖ ≤ 1/4) :
    Short (X-Y) (3/8) := by
  have hlow : ‖aux Y‖ ≤ 1/4 := by
    unfold aux
    refine (norm_snd_le _).trans ?_
    rw [pair_symm_norm]
    exact (norm_fst_le _).trans hy
  have hhi := (norm_snd_le Y).trans hy
  have he : aux (X-Y) = aux X - aux Y := by simp only [aux,Prod.fst_sub,map_sub,Prod.snd_sub]
  rw [Short,he,Prod.snd_sub,Prod.fst_sub,Prod.snd_sub]
  refine ⟨(norm_sub_le _ _).trans ?_,(norm_sub_le _ _).trans ?_,(norm_sub_le _ _).trans ?_⟩
  · linarith only [hlow,hx.1]
  · linarith only [(norm_fst_le _).trans hhi,hx.2.1]
  linarith only [(norm_snd_le _).trans hhi,hx.2.2]

omit [NeZero p] in
lemma vanish {X : Bundle m u q} (hi : integral (encode P.R P.dual X))
    (hs : Short X (3/8)) (h : vis X = 0) : X = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := (encoded_int _ _ _).mp hi
  have ha : aux X = 0 := Nil.integral_small (pair_symm_int (a:=m) (b:=u) h₁).2
    (hs.1.trans_lt (by norm_num))
  have hf : X.1 = 0 := (pair m u).symm.injective (by
    rw [map_zero]
    exact Prod.ext h ha)
  rw [hf,map_zero,sub_zero] at h₂
  have hω := Nil.integral_small h₂ (hs.2.1.trans_lt (by norm_num))
  rw [hf,hω,map_zero,map_zero,sub_zero,sub_zero] at h₃
  have hd := Nil.integral_small h₃ (hs.2.2.trans_lt (by norm_num))
  exact Prod.ext hf (Prod.ext hω hd)

theorem compatible (hn : 2 ≤ n) (h : Cost m u q n) (hz : Lifts n Z) (hg : Grid E Z n)
    (i : Label Z u q) : Compatible (patch P Z n E i) (budget n)⁻¹ := by
  rintro _ ⟨x,X,hx,hi,rfl⟩ _ ⟨y,Y,hy,hj,rfl⟩ z hγ hsmall
  let D := encode P.R P.dual
  let v := D.symm z
  have he : ‖v‖ ≤ eps n := (decode_bound _ _ _).trans
    ((mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)).trans h.inverse)
  have hs : ‖v‖ ≤ 1/4 :=
    he.trans ((eps_le hn).trans_eq (by norm_num [eps]))
  have hδ : integral (D (Y-X-v)) := by
    rw [map_sub,map_sub,show D v = z from D.apply_symm_apply _]
    exact hγ
  have h₁ := (encoded_int P.R P.dual _).mp hδ
  have hi' : integral (vis Y - vis X - vis v) := by
    have hh : integral (vis (Y-X-v)) := (pair_symm_int h₁.1).1
    simpa only [vis,Prod.fst_sub,map_sub] using hh
  have hle : ‖vis v‖ ≤ eps n := by
    unfold vis
    apply (norm_fst_le _).trans
    rw [pair_symm_norm]
    exact (norm_fst_le _).trans he
  have heq := proposal_eq hg hi.1 hj.1 hi' hle hz.affineLift
  have hzero : vis (Y-X-v) = 0 := by
    simpa only [vis,Prod.fst_sub,map_sub] using sub_eq_zero.mpr heq
  have hh := vanish (P:=P) hδ ((match_close hi hj hx.short hy.short).sub_small hs) hzero
  change D Y - D X = z
  rw [← map_sub,sub_eq_zero.mp hh]
  exact D.apply_symm_apply _

#print axioms compatible
#print axioms match_prob
end Cyclic.Orders.NearFour.Exact.Fast
end
