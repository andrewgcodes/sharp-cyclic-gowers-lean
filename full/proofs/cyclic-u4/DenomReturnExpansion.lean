import DenomReturnVariable
import PartnersStripCarry

/-! Closure properties of a list of translated Z terms plus a linear
readout of bounded rational quadratic lifts. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}

variable {G : Type} [AddCommGroup G]

theorem char_mono {X : G → ℚ} (h : Strip.Char m X) (hm : m ≤ n) : Strip.Char n X :=
  ⟨h.1,fun x => (h.2.1 x).trans (pow_le_pow_right₀ (by norm_num) hm),h.2.2⟩

theorem coord_delta (Q : G → Fin d → ℚ) (u : Box G) (i : Fin d) :
    delta Q u i = delta (fun x => Q x i) u := by
  simp only [delta,alt,Pi.sub_apply]

theorem delta_shift {V : Type} [AddCommGroup V] (f : G → V) (s : G) (u : Box G) :
    delta (fun x => f (x+s)) u = delta f (u.1+s,u.2) := by
  apply congrArg alt
  funext i
  simp only [vertex,add_right_comm u.1 (shift i u.2) s]

variable {f g : J p j → ℝ}

theorem Expansion.mono (h : Expansion m f) (hm : m ≤ n) : Expansion n f := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hf⟩ := h
  exact ⟨d,hd.trans hm,e,he.trans hm,X,Y,α,s,Q,L,
    fun i => char_mono (hX i) hm,fun i => char_mono (hY i) hm,
    fun x i => (hQ x i).trans (pow_le_pow_right₀ (by norm_num) hm),hδ,hf⟩

theorem Expansion.translate (h : Expansion m f) (a : J p j) :
    Expansion m (fun x => f (x+a)) := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hf⟩ := h
  refine ⟨d,hd,e,he,X,Y,α,fun i => a+s i,fun z => Q (z+a),L,hX,hY,
    fun x => hQ (x+a),?_,?_⟩
  · intro u i
    rw [delta_shift]
    exact hδ _ i
  · intro z
    simp only [hf,add_assoc]

theorem Expansion.neg (h : Expansion m f) : Expansion m (fun x => -f x) := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hf⟩ := h
  refine ⟨d,hd,e,he,X,Y,-α,s,Q,-L,hX,hY,hQ,hδ,?_⟩
  intro z
  simp only [hf,Pi.neg_apply,smul_neg,sum_neg_distrib,LinearMap.neg_apply,neg_add]

theorem Expansion.add (h : Expansion m f) (h' : Expansion n g) :
    Expansion (m+n) (fun x => f x + g x) := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hf⟩ := h
  obtain ⟨d',hd',e',he',X',Y',α',s',Q',L',hX',hY',hQ',hδ',hg⟩ := h'
  let R := fun x => Fin.append (Q x) (Q' x)
  let M := L.comp (LinearMap.funLeft ℚ ℚ (Fin.castAdd e')) +
    L'.comp (LinearMap.funLeft ℚ ℚ (Fin.natAdd e))
  have hm := Nat.le_add_right m n
  have hn := Nat.le_add_left n m
  refine ⟨d+d',Nat.add_le_add hd hd',e+e',Nat.add_le_add he he',
    Fin.append X X', Fin.append Y Y', Fin.append α α', Fin.append s s', R, M,?_,?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact char_mono (hX i) hm
    | right i => rw [Fin.append_right]; exact char_mono (hX' i) hn
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact char_mono (hY i) hm
    | right i => rw [Fin.append_right]; exact char_mono (hY' i) hn
  · intro x i
    unfold R
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hQ x i).trans (pow_le_pow_right₀ (by norm_num) hm)
    | right i =>
      rw [Fin.append_right]
      exact (hQ' x i).trans (pow_le_pow_right₀ (by norm_num) hn)
  · intro u i
    rw [coord_delta]
    induction i using Fin.addCases with
    | left i =>
      simp only [R,Fin.append_left]
      simpa only [coord_delta] using hδ u i
    | right i =>
      simp only [R,Fin.append_right]
      simpa only [coord_delta] using hδ' u i
  · intro x
    have huv : M (R x) = L (Q x) + L' (Q' x) := by
      have ha : LinearMap.funLeft ℚ ℚ (Fin.castAdd e') (R x) = Q x :=
        funext (Fin.append_left (Q x) (Q' x))
      have hb : LinearMap.funLeft ℚ ℚ (Fin.natAdd e) (R x) = Q' x :=
        funext (Fin.append_right (Q x) (Q' x))
      simp only [M,LinearMap.add_apply,LinearMap.comp_apply,ha,hb]
    dsimp only
    rw [hf,hg,huv,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    abel

theorem Expansion.sub (h : Expansion m f) (h' : Expansion n g) :
    Expansion (m+n) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Expansion.quad (Q : J p j → Fin d → ℚ) (L : (Fin d → ℚ) →ₗ[ℚ] ℝ)
    (hQ : ∀ x i, |Q x i| ≤ (2:ℚ)^m) (hδ : ∀ u i, ∃ z : ℤ, delta Q u i = (z:ℚ)) :
    Expansion (d+m) (fun x => L (Q x)) := by
  refine ⟨0,Nat.zero_le _,d,Nat.le_add_right _ _,0,0,0,0,Q,L,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,hδ,?_⟩
  · exact fun x i => (hQ x i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  · simp

theorem Expansion.linear (Q : J p j → Fin d → ℚ) (L : (Fin d → ℚ) →ₗ[ℚ] ℝ)
    (hQ : ∀ x i, |Q x i| ≤ (2:ℚ)^m)
    (hi : ∀ x y i, ∃ z : ℤ, defect Q x y i = (z:ℚ)) :
    Expansion (d+m) (fun x => L (Q x)) := by
  apply Expansion.quad Q L hQ
  rintro ⟨x,a,b,c⟩ i
  rw [coord_delta,delta_planes,Strip.plane_def,Strip.plane_def]
  have h (x y) : Strip.Whole (defect (fun u => Q u i) x y) := hi x y i
  exact ((h _ _).sub (h _ _)).sub ((h _ _).sub (h _ _))

theorem Expansion.integer (P : Fin d → ℝ) (z : J p j → Fin d → ℤ)
    (hz : ∀ x i, (z x i).natAbs ≤ 2^m) :
    Expansion (d+m) (fun x => ev P (z x)) := by
  let Q := fun x => Short.rat (z x)
  let L := Fintype.linearCombination ℚ P
  have he : (fun x => ev P (z x)) = (fun x => L (Q x)) := by
    ext x
    simp only [L,Q,Fintype.linearCombination_apply,ev,Short.rat,Int.cast_smul_eq_zsmul]
  rw [he]
  apply Expansion.linear Q L
  · exact fun x i => abs_cast_bound (hz x i)
  · intro x y i
    exact ⟨defect z x y i,by simp [Q,defect,Short.rat]⟩

#print axioms Expansion.add
#print axioms Expansion.integer
end Cyclic.Denom.Return
end
