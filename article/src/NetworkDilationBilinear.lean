import NetworkDilationChain

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable [Module ℚ V] {K L : ℕ} {D : Finset V}

def shiftedRange (d M L : ℕ) := L * (2*(d*M+1)+1)^d

def Err (B : H → H → V) (P : Read d V) (β : H → H →+ Tor d) (x y : H) :=
  B x y - P (rep (β x y))

theorem reproject (M : IMat d d) (hm : ∀ i j, (M i j).natAbs ≤ m)
    (P P' : Read d V) (he : P = P'.comp (mapQ M)) (β : H → H →+ Tor d)
    (B : H → H → V) (h : ∀ x, cnt (Err B P β x) ≤ L) :
    ∀ x, cnt (Err B P' (fun x => (mapT M).comp (β x)) x) ≤ shiftedRange d m L := by
  intro x
  let g := fun y => mapQ M (rep (β x y)) - rep (mapT M (β x y))
  have hi (y : H) : Integral (g y) := by
    unfold g
    rw [Integral,map_sub,res_mapQ,res_rep,res_rep,sub_self]
  have hb (y : H) : Bound ((d*m+1:ℕ):ℚ) (g y) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_one] using
      (mapQ_bound hm (rep_bound (β x y))).sub (rep_bound (mapT M (β x y)))
  have hc := cnt_add (h x) (cnt_map P' (integral_count g hi hb))
  unfold Err
  simpa only [shiftedRange,Err,he,LinearMap.comp_apply,g,map_sub,sub_add_sub_cancel,
    AddMonoidHom.comp_apply] using hc

def bTest (K L : ℕ) := K * (L*L*L)
def bMatrix (d K L : ℕ) := Short.bound d ((6*bTest K L+3)*(3+3))
def bRange (d K L : ℕ) := shiftedRange d (bMatrix d K L) L

/-- One common projection works for every row defect. -/
theorem bilinear (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hlarge : bTest K L < p) (B : H → H → V) (P : Read d V)
    (hdef : ∀ y a b, Cube.defect (fun x => B x y) a b ∈ D) (hd : D.card ≤ K)
    (h : ∀ a, Row P B L a) :
    ∃ (P' : Read d V) (γ : H →+ H →+ Tor d), ∀ x, cnt (Err B P' γ x) ≤ bRange d K L := by
  unfold Row at h
  choose β hβ using h
  obtain ⟨M,P',hm,he,hz⟩ := fibre_projection hp hann hlarge P 3
  let γ := fun x => (mapT M).comp (β x)
  have hadd (a b : H) : γ (a+b) = γ a + γ b := by
    let w := fun y => rep (β a y) + rep (β b y) - rep (β (a+b) y)
    have hw (y : H) : Bound ((3:ℕ):ℚ) (w y) :=
      (((rep_bound _).add (rep_bound _)).sub (rep_bound _)).mono (by norm_num)
    have hr (y : H) : res d (w y) = (β a + β b - β (a+b)) y := by
      simp only [w,map_sub,map_add,res_rep,AddMonoidHom.sub_apply,AddMonoidHom.add_apply]
    have hc := (card_values (fun y => Cube.defect (fun x => B x y) a b) D
      (fun y => hdef y a b)).trans hd
    have ht : cnt (fun y => P (w y)) ≤ bTest K L := by
      have hs := cnt_sub hc (cnt_sub (cnt_add (hβ a) (hβ b)) (hβ (a+b)))
      apply le_trans _ hs
      apply le_of_eq
      apply congrArg cnt
      funext y
      simp only [Cube.defect,w,map_sub,map_add]
      abel
    obtain ⟨A,y,hA,hy,hf⟩ := large_atom _ ht
    have h₀ := hz (β a + β b - β (a+b)) w A y hy hA hf (fun y _ => hw y) (fun y _ => hr y)
    apply AddMonoidHom.ext
    intro y
    have h₁ := DFunLike.congr_fun h₀ y
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
      AddMonoidHom.zero_apply,map_sub,map_add,sub_eq_zero] at h₁
    exact h₁.symm
  exact ⟨P',AddMonoidHom.mk' γ hadd,reproject M hm P P' he β B hβ⟩

#print axioms bilinear

end Cyclic.Network.Dilation
end
