import NetworkDilationDensity
import NetworkDilationBilinear

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

abbrev Bil (H : Type) [AddCommGroup H] (d : ℕ) := H →+ H →+ Tor d

def skewLift (β : Bil H d) (x y : H) := rep (β x y) - rep (β y x)

def rectLift (β : Bil H d) (a b x y : H) :=
  (skewLift β a x - skewLift β b x) - (skewLift β a y - skewLift β b y)

omit [Fintype H] in
lemma rectLift_bound (β : Bil H d) (a b x y : H) : Bound 8 (rectLift β a b x y) := by
  have h (a x : H) : Bound (1+1) (skewLift β a x) := (rep_bound _).sub (rep_bound _)
  exact (((h a x).sub (h b x)).sub ((h a y).sub (h b y))).mono (by norm_num)

omit [Fintype H] in
lemma rectLift_res (β : Bil H d) (a b x y : H) :
    res d (rectLift β a b x y) = (β - β.flip) (a-b) (x-y) := by
  simp only [rectLift,skewLift,map_sub,res_rep,AddMonoidHom.sub_apply,AddMonoidHom.flip_apply]

variable [Module ℚ V] {L : ℕ}

def sTest (L : ℕ) := 2*(L*L)^4
def sMatrix (d L : ℕ) := Short.bound d ((6*sTest L+3)*8)
def sRange (d L : ℕ) := shiftedRange d (sMatrix d L) L

omit [Fintype H] in
lemma rectLift_zero (B : H → H → V) (hB : ∀ x y, B x y = B y x)
    (P : Read d V) (β : Bil H d) {S : Finset (H×H)}
    (h₁ : ∀ x y y', (x,y) ∈ S → (x,y') ∈ S → Err B P β x y = Err B P β x y')
    (h₂ : ∀ y x x', (x,y) ∈ S → (x',y) ∈ S → Err B P β y x = Err B P β y x')
    {a b x y : H} (hr : rect S (a,b) (x,y)) :
    rectLift β a b x y ∈ LinearMap.ker P := by
  have h (u v : H) : P (skewLift β u v) = Err B P β v u - Err B P β u v := by
    rw [skewLift,map_sub,Err,Err,hB v u]
    abel
  obtain ⟨⟨hax,hbx⟩,hay,hby⟩ := hr
  rw [LinearMap.mem_ker,rectLift,map_sub,map_sub,map_sub,h,h,h,h,
    h₁ a x y hax hay,h₁ b x y hbx hby,h₂ x a b hax hbx,h₂ y a b hay hby]
  abel

theorem symmetry (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hl : 0 < L) (hlarge : sTest L < p) (B : H → H → V) (hB : ∀ x y, B x y = B y x)
    (P : Read d V) (β : Bil H d) (h : ∀ x, cnt (Err B P β x) ≤ L) :
    ∃ (P' : Read d V) (γ : Bil H d), (∀ x y, γ x y = γ y x) ∧
      ∀ x, cnt (Err B P' γ x) ≤ sRange d L := by
  obtain ⟨M,P',hm,he,hz⟩ := simultaneous_projection hp hann hlarge P 8
  obtain ⟨S,hS,h₁,h₂⟩ := color (Err B P β) h
  obtain ⟨A,hA,hg⟩ := dense_rows (rect S) (by positivity) (rectangles S hS)
  have hd : size (H×H) ≤ (sTest L:ℝ) * num (fun z => z ∈ A) := by
    have ha : num (fun z => z ∈ A) = A.card := by
      unfold num
      congr 2
      ext
      simp
    rw [ha]
    unfold size sTest
    exact_mod_cast hA
  obtain ⟨U,hU,hf⟩ := dense_diff _ hd
  let γ := (AddMonoidHom.compHom (mapT M)).comp β
  have ht : γ - γ.flip = 0 := by
    apply char_vanish hp hann hlarge _ hU (c := 0)
    intro w hw
    obtain ⟨a,b,hab,rfl⟩ := hf _ hw
    have h' : size (H×H) ≤ (sTest L : ℝ) * num (rect S (a,b)) := by
      unfold sTest
      push_cast
      simpa only [Nat.cast_pow,Nat.cast_mul] using hg _ hab
    obtain ⟨Y,hY,hy⟩ := dense_diff _ h'
    have hproj : (mapT M).comp ((β-β.flip) (a-b)) = 0 := by
      apply hz _ Y hY
      intro u hu
      obtain ⟨x,y,hr,rfl⟩ := hy u hu
      exact ⟨rectLift β a b x y,rectLift_zero B hB P β h₁ h₂ hr,
        by simpa using rectLift_bound β a b x y,rectLift_res β a b x y⟩
    apply AddMonoidHom.ext
    intro y
    have h₀ := DFunLike.congr_fun hproj y
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.flip_apply,
      map_sub] at h₀
    simp only [map_sub,AddMonoidHom.sub_apply,AddMonoidHom.flip_apply]
    exact h₀
  refine ⟨P',γ,?_,reproject M hm P P' he β B h⟩
  intro x y
  have hxy := DFunLike.congr_fun (DFunLike.congr_fun ht x) y
  rw [AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.flip_apply,
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply] at hxy
  exact sub_eq_zero.mp hxy

#print axioms symmetry

end Cyclic.Network.Dilation
end
