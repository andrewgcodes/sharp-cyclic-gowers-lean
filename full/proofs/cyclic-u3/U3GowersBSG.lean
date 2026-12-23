import CubeHierarchy
import Mathlib.Combinatorics.Additive.Energy

/-! Balog–Szemerédi–Gowers for arbitrary finite subsets, using the four-walk
count of CubicTools. No finiteness assumption on the ambient group. -/
noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def rep (S : Finset G) (a b : S) (v : S × S) := (a:G) - b = (v.1:G) - v.2

theorem card_energy (S : Finset G) :
    (S.addEnergy S : ℝ) = num (fun z : (S × S) × S × S => rep S z.1.1 z.1.2 z.2) := by
  symm
  unfold num addEnergy
  apply congrArg Nat.cast
  refine card_nbij (fun z => (((z.1.1:G), (z.1.2:G)), ((z.2.2:G), (z.2.1:G)))) ?_ ?_ ?_
  · intro z hz
    have he := sub_eq_sub_iff_add_eq_add.mp ((mem_filter.mp hz).2 : rep S z.1.1 z.1.2 z.2)
    exact mem_filter.mpr ⟨by simp, he.trans (add_comm _ _)⟩
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext (Subtype.ext e.1.1) (Subtype.ext e.1.2))
      (Prod.ext (Subtype.ext e.2.2) (Subtype.ext e.2.1))
  · rintro ⟨⟨a,b⟩,c,d⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    simp only [mem_product] at hz
    refine ⟨((⟨a,hz.1.1⟩,⟨b,hz.1.2⟩),⟨d,hz.2.2⟩,⟨c,hz.2.1⟩),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))⟩

section
omit [DecidableEq G]

theorem deterministic_rep (S : Finset G) : deterministic (rep S) := by
  constructor
  · exact fun _ _ _ _ h h' => Subtype.ext (sub_right_inj.mp (Eq.trans h (Eq.symm h')))
  · exact fun _ _ _ _ h h' => Subtype.ext (sub_left_inj.mp (Eq.trans h (Eq.symm h')))

theorem rep_limit (S : Finset G) (a b : S) : num (rep S a b) ≤ size ↥S := by
  apply num_range _ Prod.fst
  intro x y hx hy h
  have he : (x.1:G)-x.2 = (y.1:G)-y.2 := Eq.trans (Eq.symm hx) hy
  rw [h] at he
  exact Prod.ext h (Subtype.ext (sub_right_inj.mp he))

def code (S : Finset G) (s : Four (S × S)) : G :=
  ((s.1.1.1:G)-s.1.1.2 - ((s.1.2.1:G)-s.1.2.2)) +
  ((s.2.1.1:G)-s.2.1.2 - ((s.2.2.1:G)-s.2.2.2))

theorem available_code {S : Finset G} {a b : S} {s : Four (S × S)}
    (h : available (rep S) a b s) : code S s = (a:G)-b := by
  obtain ⟨x,⟨h1,h2⟩,h3,h4⟩ := h
  unfold rep at h1 h2 h3 h4
  rw [code, ← h1, ← h2, ← h3, ← h4]
  abel

end

theorem bsg_diff {S : Finset G} (hs : S.Nonempty) {K : ℝ} (hk : 0 < K)
    (he : (S.card:ℝ)^3 / K ≤ (S.addEnergy S:ℝ)) :
    ∃ T : Finset G, T ⊆ S ∧ (S.card:ℝ) ≤ 8*K*T.card ∧
      ((T-T).card:ℝ) ≤ 8388608*K^9*S.card := by
  let _ : Nonempty ↥S := hs.to_subtype
  have hn : 0 < size ↥S := by simpa [size] using hs.card_pos
  rw [card_energy] at he
  obtain ⟨P,hP,h⟩ := walk_codes (rep S) (1/K) (by positivity) (deterministic_rep S)
    (rep_limit S) (by simpa only [one_div,inv_mul_eq_div,size,Fintype.card_coe] using he)
  let T := (univ.filter P).image (fun x : S => x.val)
  have ht : (T.card:ℝ) = num P := by rw [show T = _ from rfl, card_image_of_injective _ Subtype.val_injective]; rfl
  have hcard : (S.card:ℝ) = size ↥S := by simp [size]
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact a.property
  · rw [ht, hcard]
    field_simp at hP
    linarith only [hP]
  · let t := (1/K)^9 * size ↥S ^ 7 / 8388608
    have ht' : 0 < t := by unfold t; positivity
    have hm (z : G) (hz : z ∈ T-T) : t ≤ num (fun v => code S v = z) := by
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact (h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2).trans
        (num_mono fun _ hv => available_code hv)
    have hh := Cube.many_fibres _ _ _ hm
    rw [show size (Four (S × S)) = size ↥S ^ 8 by
      unfold Four; simp only [size_prod]; ring] at hh
    rw [hcard]
    apply le_of_mul_le_mul_right _ ht'
    apply hh.trans_eq
    unfold t
    field_simp

theorem bsg {S : Finset G} (hs : S.Nonempty) {n a : ℕ} (hn : 2 ≤ n) (_ha : 1 ≤ a)
    (he : (S.card:ℝ)^3 / 2^(a*n) ≤ (S.addEnergy S:ℝ)) :
    ∃ T : Finset G, T ⊆ S ∧ (S.card:ℝ)/2^((20*a+52)*n) ≤ T.card ∧
      ((T+T).card:ℝ) ≤ 2^((20*a+52)*n) * T.card := by
  obtain ⟨T,ht,hs',hd⟩ := bsg_diff hs (by positivity) he
  have hs0 : (0:ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  have ht0 : (0:ℝ) < T.card := by
    by_contra! h0
    exact (not_lt.mpr (hs'.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0))) hs0
  have hb : ((T-T).card:ℝ) / T.card ≤ (2:ℝ)^(26+10*(a*n)) := by
    rw [div_le_iff₀ ht0]
    apply hd.trans
    apply (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 8388608 * ((2:ℝ)^(a*n))^9)).trans
    rw [pow_add, mul_comm 10, pow_mul]
    exact le_of_eq (by ring)
  have he' : (26+10*(a*n))*2 ≤ (20*a+52)*n := by
    rw [Nat.add_mul  _ 52, Nat.mul_assoc]
    omega
  refine ⟨T,ht,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    apply hs'.trans
    apply mul_le_mul_of_nonneg_right _ ht0.le
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have h := Cube.plunnecke T (card_pos.mp (Nat.cast_pos.mp ht0)) 2 0
    simp only [two_smul, zero_smul, sub_zero, Nat.add_zero, Cube.len] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ ht0.le
    apply le_trans (pow_le_pow_left₀ (by positivity) hb 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) he'

#print axioms bsg
end Cyclic.U3.Analytic
