import ShortForms

/-! §7.4, controlling a map on within-tag differences. The control
depends on the map and its tagged representation only. In particular
the input height m for later tests can be increased after this choice. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Cyclic.Short
open Network Records
open Cube (len values value_mem)
set_option autoImplicit false

variable {ι H V : Type} [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {d k n m M : ℕ} {K : ℝ}

theorem sq_step (_hn : 2 ≤ n) : n ≤ n^2 := Nat.le_self_pow (by decide) _

theorem bits_double (hn : 2 ≤ n) : 2^n+2^n ≤ 2^(n^2) := by
  rw [← mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem span_box (hn : 2 ≤ n) (hd : d ≤ n) (v : ι → Fin d → ℚ)
    (hv : ∀ i, SmallVec (2^n) (v i)) (D : (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V)
    (hD : ∀ i, Box (2^(n^6)) W (D (v i))) (x : Fin d → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range v)) (hs : SmallVec (2^n) x) :
    Box (2^(n^30)) W (D x) := by
  obtain ⟨r,hr,g,_,_,h⟩ := short_basis_bits v hn hd hv
  obtain ⟨c,hc,he⟩ := h x hx hs
  have h6 : n ≤ n^6 := Nat.le_self_pow (by decide) _
  rw [← he, map_sum, show n^30 = (n^6)^5 by ring]
  simp only [map_smul]
  exact box_combo_bits (hn.trans h6) (hr.trans (hd.trans h6)) hc (fun i => hD (g i))

omit [AddCommGroup V] [Module ℚ V] in
theorem rangeSize_of_tags (T : H → Fin d → ℚ) (t : H → V) (A : Forms (Fin d → ℚ))
    (h : ∀ x y, t x = t y → T x - T y ∈ A.dualCoannihilator) :
    rangeSize (values T) A ≤ len (values t) := by
  let : DecidableEq (Fin d → ℚ) := fun a b => Classical.propDecidable (a = b)
  have hrep (u : values T) : ∃ x, T x = u.1 := by
    obtain ⟨x,_,hx⟩ := mem_image.mp u.2
    exact ⟨x,hx⟩
  choose rep he using hrep
  have hm : levels (evaluation (values T) A) ≤ levels (t ∘ rep) := by
    apply levels_le
    intro x y hxy
    apply (form_equality _ _).mpr
    intro f hf
    have hz := (Submodule.mem_dualCoannihilator _).mp (h (rep x) (rep y) hxy) f hf
    rw [he, he, map_sub, sub_eq_zero] at hz
    exact hz
  apply Nat.cast_le.mpr
  apply hm.trans
  apply card_le_card
  apply image_subset_iff.mpr
  exact fun x _ => value_mem t _

namespace Control

def pairs (t : H → V) := {z : H × H // t z.1 = t z.2}

def diff (T : H → Vec d) (t : H → V) (z : pairs t) : Vec d := T z.1.1 - T z.1.2

omit [Fintype H] [AddCommGroup V] [Module ℚ V] in
theorem diff_le (T : H → Vec d) (t : H → V) (hn : 2 ≤ n) (hT : ∀ x, Small (2^n) (T x))
    (z : pairs t) : Small (2^(n^2)) (diff T t z) := by
  intro j
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hT _ _) (hT _ _)).trans (bits_double hn))

omit [Fintype H] [AddCommGroup V] [Module ℚ V] in
theorem diff_cast (T : H → Vec d) (t : H → V) (z : pairs t) :
    rat (diff T t z) = rat (T z.1.1) - rat (T z.1.2) := by
  ext j
  simp [diff, rat]

omit [Fintype H] in
theorem diff_box (T : H → Vec d) (t : H → V) (hn : 2 ≤ n)
    (D : (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V)
    (h : ∀ x, Box (2^n) W (D (rat (T x)) - t x)) (z : pairs t) :
    Box (2^(n^3)) W (D (rat (diff T t z))) := by
  have he := box_sub_bits hn (h z.1.1) (h z.1.2)
  rw [z.2, sub_sub_sub_cancel_right] at he
  rw [diff_cast, map_sub]
  exact he

end Control

/-- Turn a short integral presentation of the perpendicular space
into short forms, by the integer projection with exactly this kernel. -/
theorem short_annihilator (hn : 2 ≤ n) (hd : d ≤ n)
    (v : ι → Vec d) (hv : ∀ i, Small (2^n) (v i)) :
    ShortForms (2^(n^5)) (Submodule.span ℚ (Set.range fun i => rat (v i))).dualAnnihilator := by
  obtain ⟨p⟩ := exists_pivot v hv
  have he : (rowSpace p.proj.row).dualCoannihilator =
      Submodule.span ℚ (Set.range fun i => rat (v i)) := by
    rw [rowSpace_perp]
    exact p.ker_proj
  rw [← he, Subspace.dualCoannihilator_dualAnnihilator_eq]
  exact ShortForms.of_rows _ (fun i j => (p.proj_le i j).trans (bound_le hn hd le_rfl))

open Control

theorem control (hn : 2 ≤ n) (hd : d ≤ n) (T : H → Vec d) (hT : ∀ x, Small (2^n) (T x))
    (D : (Fin d → ℚ) →ₗ[ℚ] V) (W : Fin k → V)
    (h : ∃ t : H → V, len (values t) ≤ K ∧ ∀ x, Box (2^n) W (D (rat (T x)) - t x)) :
    ∃ A : Forms (Fin d → ℚ), Inexpensive (2^(n^10)) K (values (rat ∘ T)) A ∧
      ∀ m ≥ n, ∀ x ∈ A.dualCoannihilator, SmallVec (2^m) x → Box (2^(m^60)) W (D x) := by
  obtain ⟨t,ht,hbox⟩ := h
  let v := fun z => rat (diff T t z)
  let P := Submodule.span ℚ (Set.range v)
  have he : P.dualAnnihilator.dualCoannihilator = P :=
    Subspace.dualAnnihilator_dualCoannihilator_eq
  have h2 := sq_step hn
  refine ⟨P.dualAnnihilator,⟨?_,?_⟩,?_⟩
  · rw [show n^10 = (n^2)^5 by ring]
    exact short_annihilator (hn.trans h2) (hd.trans h2) _ (diff_le T t hn hT)
  · refine (rangeSize_of_tags _ t _ ?_).trans ht
    intro x y hxy
    rw [he]
    change rat (T x) - rat (T y) ∈ P
    rw [← show rat (diff T t ⟨(x,y),hxy⟩) = _ from diff_cast T t ⟨(x,y),hxy⟩]
    exact Submodule.subset_span (Set.mem_range_self (f := v) ⟨(x,y),hxy⟩)
  · intro m hm x hx hs
    rw [he] at hx
    have hnm := hn.trans hm
    have hm2 := sq_step hnm
    have hsq := Nat.pow_le_pow_left hm 2
    have h3 : n^3 ≤ (m^2)^6 := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_left hm 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    rw [show m^60 = (m^2)^30 by ring]
    apply span_box (hnm.trans hm2) (hd.trans (hm.trans hm2)) v _ D W _ x hx (hs.bits_mono hm2)
    · exact fun z => (smallVec_rat (by positivity) (diff_le T t hn hT z)).bits_mono hsq
    · exact fun z => box_bits_mono (diff_box T t hn D W hbox z) h3

#print axioms span_box
#print axioms short_annihilator
#print axioms control

end Cyclic.Short
end
