import NetworkCommon
import ShortRows
import ShortBox

/-! Short rational lifts of the local coordinate maps, chosen linearly
even when the preliminary common columns have dependencies. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

namespace RankBound
open Short (SmallVec)
variable [Module ℚ V]
variable {m r : ℕ}

abbrev Q (d : ℕ) := Fin d → ℚ
abbrev Map (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] := Q d →ₗ[ℚ] V

def read (P : Fin k → V) : Map k V := Fintype.linearCombination ℚ P

lemma read_rat (P : Fin k → V) (c : Vec k) : read P (rat c) = ev P c := by
  simp only [read,Fintype.linearCombination_apply,rat,Int.cast_smul_eq_zsmul,ev]

def std (k : ℕ) (i : Fin k) : Q k := Pi.single i 1

lemma read_std (x : Q k) : read (std k) x = x := by
  simp only [read,std,Fintype.linearCombination_apply,← Pi.single_smul',smul_eq_mul,mul_one]
  exact univ_sum_single _

lemma standard (x : Q k) : Box m (std k) x ↔ SmallVec m x := by
  unfold Box Short.SmallVec
  simp only [← read_rat,read_std,Nat.cast_smul_eq_nsmul]
  rfl

lemma realize {P : Fin k → V} {v : V} (h : Box m P v) :
    ∃ x, SmallVec m x ∧ read P x = v := by
  obtain ⟨q,c,hq,hq',hc,he⟩ := h
  have hq₀ : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨(q:ℚ)⁻¹ • rat c,⟨q,c,hq,hq',hc,smul_inv_smul₀ hq₀ _⟩,?_⟩
  rw [map_smul,read_rat,← he,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hq₀]

lemma std_combo (hn : 2 ≤ n) (hd : d ≤ n) {c : Q d} (hc : SmallVec (2^n) c)
    (f : Fin d → Q k) (hf : ∀ i, SmallVec (2^n) (f i)) :
    SmallVec (2^(n^5)) (∑ i, c i • f i) :=
  (standard _).mp (Short.box_combo_bits hn hd hc (fun i => (standard _).mpr (hf i)))

lemma small_add (hn : 2 ≤ n) {x y : Q k}
    (hx : SmallVec (2^n) x) (hy : SmallVec (2^n) y) : SmallVec (2^(n^3)) (x+y) :=
  (standard _).mp (Short.box_add_bits hn ((standard _).mpr hx) ((standard _).mpr hy))

lemma small_three (hn : 2 ≤ n) {x y z : Q k}
    (hx : SmallVec (2^n) x) (hy : SmallVec (2^n) y) (hz : SmallVec (2^n) z) :
    SmallVec (2^(n^9)) (x+y+z) := by
  have h : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have he := small_add (hn.trans h) (small_add hn hx hy) (hz.bits_mono h)
  rw [← pow_mul _ 3 3] at he
  exact he

theorem lift_map (hn : 2 ≤ n) (hd : d ≤ n) (U : Fin d → V) (P : Fin k → V)
    (S : Set (Vec d)) (hs : ∀ c ∈ S, Small (2^n) c)
    (h : ∀ c ∈ S, Box (2^n) P (ev U c)) :
    ∃ Z : Map d (Q k), ∀ c ∈ S,
      SmallVec (2^(n^25)) (Z (rat c)) ∧ read P (Z (rat c)) = ev U c := by
  have hr (c : S) := realize (h c c.property)
  choose y hy he using hr
  obtain ⟨p⟩ := Short.exists_pivot (fun c : S => c.val) (fun c => hs c c.property)
  refine ⟨p.interpolate y,?_⟩
  intro c hc
  constructor
  · rw [show rat c = Short.rat c by rfl,p.interpolate_apply]
    have hq : SmallVec (2^(n^5)) (fun i => (p.coeff c i:ℚ) / p.D) := by
      have hu := Short.bound_le hn hd (le_refl (2^n))
      refine ⟨p.D,p.coeff c,p.D_pos,p.D_le.trans (Short.height_le_bound.trans hu),
        fun i => (p.coeff_le c (hs c hc) i).trans hu,?_⟩
      funext i
      rw [Pi.smul_apply,smul_eq_mul,mul_div_cancel₀ _ p.D_ne]
      rfl
    have h₁ : n ≤ n^5 := Nat.le_self_pow (by decide) _
    have h₂ := std_combo (hn.trans h₁) (p.le.trans (hd.trans h₁)) hq
      (fun i => y (p.row i)) (fun i => (hy _).bits_mono h₁)
    rw [← pow_mul _ 5 5] at h₂
    exact h₂
  · rw [show rat c = Short.rat c by rfl,p.interpolate_apply,map_sum]
    have hm : Short.rat c ∈ Submodule.span ℚ (Set.range fun a : S => Short.rat a.val) :=
      Submodule.subset_span (Set.mem_range_self (⟨c,hc⟩ : S))
    have hp := p.reconstruct_map (read U) c hm
    change (p.D:ℚ) • read U (rat c) =
      ∑ i, (p.coeff c i:ℚ) • read U (rat (p.row i).val) at hp
    simp only [read_rat] at hp
    simp only [map_smul,he,div_eq_inv_mul,mul_smul,← smul_sum]
    rw [← hp,inv_smul_smul₀ p.D_ne]

#print axioms lift_map

end RankBound
end Cyclic.Network
end
