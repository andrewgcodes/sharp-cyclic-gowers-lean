import DenomReturnZ

/-! The model has controlled third differences on all cubes of J. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}

variable {G : Type} [AddCommGroup G]

theorem vary_quad (Q : G → Fin e → ℚ) (L : (Fin e → ℚ) →ₗ[ℚ] ℝ)
    (hq : ∀ x i, |Q x i| ≤ (2:ℚ)^m) (hi : ∀ u i, ∃ z : ℤ, delta Q u i = (z:ℚ)) :
    Vary (e+(m+3)) (delta (fun x => L (Q x))) := by
  apply Vary.fixed (P := fun i => L (Pi.single i 1))
  intro u
  have hq' (i) : |delta Q u i| ≤ (2:ℚ)^(m+3) := by
    obtain ⟨x,a,b,c⟩ := u
    rw [coord_delta,delta_planes]
    have h (y) := Strip.abs_plane (f := fun x => Q x i) (fun x => hq x i) y b c
    exact (abs_sub _ _).trans ((add_le_add (h x) (h (x+a))).trans_eq (by rw [pow_add]; ring))
  choose z hz he using fun i => Strip.bounded_integer (hi u i) (hq' i)
  have hδ : delta (fun x => L (Q x)) u = L (delta Q u) :=
    (map_alt L (fun i => Q (vertex i u))).symm
  have he' : delta Q u = Short.rat z := funext he
  rw [hδ,he']
  exact ⟨z,hz,eval_columns L z⟩

def deltaBits (m : ℕ) := m*zBits m+(m+(m+3))

theorem Expansion.variable [NeZero p] {f : J p j → ℝ} (h : Expansion m f) :
    Vary (deltaBits m) (delta f) := by
  obtain ⟨d,hd,e,he,X,Y,α,s,Q,L,hX,hY,hQ,hδ,hf⟩ := h
  let F := fun i z => Z (X i) (Y i) (z+s i) • α i
  have hv := Vary.sum (fun i => delta (F i)) (fun i => vary_Z (hX i) (hY i) (s i) (α i))
  have h₁ := hv.add (vary_quad Q L hQ hδ)
  have hb : d*zBits m+(e+(m+3)) ≤ deltaBits m :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hd) (Nat.add_le_add_right he _)
  convert h₁.mono hb using 1
  funext u
  simp only [delta,hf,F,alt,Finset.sum_sub_distrib]
  abel

#print axioms Expansion.variable
end Cyclic.Denom.Return
end
