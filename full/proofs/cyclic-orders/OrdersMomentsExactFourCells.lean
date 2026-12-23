import OrdersMomentsExactFourSpectrum

/-! A radix color on the evaluation lattice, followed by a Fourier
color, forces exact equality of all evaluations on the fibre. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d B m : ℕ} {X : Type} [Fintype X] [Nonempty X] [NeZero p]
  {U : Fin d → ZMod p} {S : Finset (ZMod p)}

lemma big_fibre {Y : Type} [Fintype Y] [Nonempty Y] (t : X → Y) :
    ∃ s : Finset X, s.Nonempty ∧ Fintype.card X ≤ Fintype.card Y * s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, t x = t y := by
  obtain ⟨y,hy⟩ := large_class t
  let s := univ.filter fun x => t x = y
  have hh : Fintype.card X ≤ Fintype.card Y * s.card := by
    simpa only [s,Fintype.card_subtype] using hy
  have hs : s.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hh;exact (Nat.not_lt_of_ge hh) Fintype.card_pos))
  exact ⟨s,hs,hh,fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩

omit [NeZero p] in
lemma restrict_cell (hm : 0 < m) (U : Fin d → ZMod p) (S : Finset (ZMod p)) (f : X → Z d) :
    ∃ s : Finset X, s.Nonempty ∧ Fintype.card X ≤
      m^(finrank ℤ (test (rows U S)).range) * s.card ∧
      ∃ q : ↥s → Z d, ∀ x y : ↥s, ∀ z ∈ S,
        pair (f x-f y) (gridLift U z) = m * pair (q x-q y) (gridLift U z) := by
  let T := test (rows U S)
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨t,q,he⟩ := residue hm (fun x => T.rangeRestrict (f x))
  obtain ⟨s,hs,hc,ht⟩ := big_fibre t
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  have surj : Function.Surjective T.rangeRestrict := by
    rintro ⟨y,v,rfl⟩; exact ⟨v,rfl⟩
  choose v hv using fun x => surj (q x)
  refine ⟨s,hs,hc,fun x => v x,?_⟩
  intro x y z hz
  have h := he x y (ht _ x.property _ y.property)
  rw [← hv,← hv,← map_sub,← map_sub] at h
  exact congrFun (congrArg Subtype.val h) ⟨z,hz⟩

lemma freq_cell (hm : 16*d*B ≤ m) (hpos : 0 < m)
    {f q : X → Z d} (hf : ∀ x y i, (f x i - f y i).natAbs < B)
    (ht : ∀ x y, ∀ z ∈ S, pair (f x-f y) (gridLift U z) =
      m * pair (q x-q y) (gridLift U z)) :
    ∃ s : Finset X, s.Nonempty ∧ Fintype.card X ≤ (polar S).card*s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, test (rows U S) (f x-f y) = 0 := by
  let o := Classical.arbitrary X
  have he (x : X) (z : ZMod p) (hz : z ∈ S) :
      |(pair (q x-q o) (gridLift U z):ℝ)| ≤ p*(1/16:ℝ) := by
    have h₁ (i) : |(gridLift U z i:ℝ)| ≤ (p:ℝ) := by
      exact_mod_cast rep_abs (U i*z)
    have h₂ := pair_bound (a := f x-f o) (b := B) (Nat.cast_nonneg _) (fun i => (hf x o i).le) h₁
    rw [ht x o _ hz,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₂
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hpos : (0:ℝ)<m)
    have h₃ : (16:ℝ)*d*B ≤ m := by exact_mod_cast hm
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg p)]
  have hp : Nonempty ↥(polar S) := ⟨0,polar_zero _⟩
  let c := fun x => (⟨frequency U (q x-q o),polar_mem (he x)⟩ : ↥(polar S))
  obtain ⟨s,hs,hc,hsame⟩ := big_fibre c
  rw [Fintype.card_coe] at hc
  refine ⟨s,hs,hc,?_⟩
  intro x hx y hy
  have hxy : frequency U (q x-q o) = frequency U (q y-q o) :=
    congrArg Subtype.val (hsame _ hx _ hy)
  funext z
  have hsmall (x : X) : |(pair (q x-q o) (gridLift U z):ℝ)| < p/2 := by
    have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
    linarith [he x z z.property]
  have h₁ := pair_center U _ _ (hsmall x)
  rw [hxy,← pair_center U _ _ (hsmall y)] at h₁
  have h₂ : test (rows U S) (q x - q o) z = test (rows U S) (q y - q o) z :=
    Int.cast_injective (α := ℝ) h₁
  rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,sub_left_inj] at h₂
  change pair (f x-f y) (gridLift U z) = 0
  rw [ht x y _ z.property]
  have hz : pair (q x-q y) (gridLift U z) = 0 := by
    change test (rows U S) (q x-q y) z = 0
    rw [map_sub,Pi.sub_apply,h₂,sub_self]
  rw [hz,mul_zero]

#print axioms restrict_cell
#print axioms freq_cell
end Saturate
end Cyclic.Orders.NearFour.Exact
end
