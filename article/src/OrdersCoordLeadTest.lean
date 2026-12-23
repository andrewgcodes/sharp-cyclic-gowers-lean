import OrdersCoordDifference

/-! Leading differences of shifted paths, with the weighted
cross correction kept explicit until the character-lowering theorem. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

namespace Test
variable (L : Test G) {u v : ℤ → Vec d}

lemma value_diff (hu : G.Curve u) (h : ℤ) (hk : L.k = k+1) :
    pairing L.l (lead k (fun n => u (n+h) - u n)) = (h:ℝ)*L.value u := by
  have hd := L.degree hu
  rw [hk] at hd
  rw [value,hk,pairing_lead,pairing_lead]
  simp only [map_sub]
  exact sLead_diff hd h

lemma lead_const (k : ℕ) (hk : 1 ≤ k) (x : Vec d) :
    pairing L.l (lead k (fun _ => x)) = 0 := by
  rw [pairing_lead]
  exact sLead_zero_of_lt (curveGrading.const (k := 0) _) hk

lemma period_one (hk : L.k = 1) (g : Cycle G p) :
    ∃ z : ℤ, (p:ℝ)*L.value g.path = z := by
  have he := L.value_diff g.curve p (k := 0) hk
  simp only [lead,zero_add,g.zero,sub_zero,Int.cast_natCast] at he
  have hh := g.periodic 0 (p:ℤ) (by simp)
  have hi : integral (g.path p) := by simpa [Model.EquivMod,g.zero] using hh
  rw [← he]
  exact pairing_whole _ hi

variable (hr : Cross G.w (L.k-1)
  (fun x y => pairing L.l (G.mul x y) - (pairing L.l x + pairing L.l y)))
include hr

lemma lead_mul_lower (hu : G.Curve u) (hv : G.Curve v)
    (hl : Lower G u ∨ Lower G v) (hk : L.k = k+1) (hk' : 1 ≤ k) :
    pairing L.l (lead k (fun n => G.mul (u n) (v n))) =
      pairing L.l (lead k u) + pairing L.l (lead k v) := by
  have h := sLead_zero_of_lt (cross_lower hr hu hv hl) (k := k) (by omega)
  rw [pairing_lead,pairing_lead,pairing_lead,← sLead_add,← sub_eq_zero,← sLead_sub]
  exact h

theorem shift_value_of_cross (g : Cycle G p) (h : ℤ) (hk : L.k = k+1) (hpos : 1 ≤ k) :
    pairing L.l (lead k (fun n => (g.shift h).path n - g.path n)) = (h:ℝ) * L.value g.path := by
  have he : (g.shift h).path =
      (fun n => G.mul (G.mul (G.inv (g.x h)) (g.path (n+h))) (G.inv (g.gamma h))) :=
    funext (g.shift_path h)
  let u := fun n => g.path (n+h)
  have hu : G.Curve u := curve_shift g.curve h
  have ha := G.curve_const (G.inv (g.x h))
  have hb := G.curve_const (G.inv (g.gamma h))
  rw [← L.value_diff g.curve h hk,lead_sub,lead_sub,map_sub,map_sub,he]
  rw [L.lead_mul_lower hr (ha.mul hu) hb (.inr (lower_const _ _)) hk hpos,
    L.lead_mul_lower hr ha hu (.inl (lower_const _ _)) hk hpos,
    L.lead_const _ hpos,L.lead_const _ hpos,zero_add,add_zero]

lemma period_succ (hk : L.k = k+1) (hpos : 1 ≤ k) (g : Cycle G p) :
    ∃ z : ℤ, (p:ℝ)*L.value g.path = z := by
  let t := rightDiff G g.path (p:ℤ)
  have ht : Lower G t := rightDiff_lower g.curve p
  have he := L.lead_mul_lower hr g.curve ht.curve (.inr ht) hk hpos
  rw [show (fun n => G.mul (g.path n) (t n)) = (fun n => g.path (n+p))
    from funext (rightDiff_mul G g.path p)] at he
  have hv := L.value_diff g.curve p hk
  rw [lead_sub,map_sub,Int.cast_natCast,he,add_sub_cancel_left] at hv
  rw [← hv,pairing_lead]
  exact sLead_integral _ (fun n => pairing_whole _ (g.rightDiff_integral n))

theorem period_value_of_cross (g : Cycle G p) :
    ∃ z : ℤ, (p:ℝ) * L.value g.path = z := by
  rcases Nat.eq_or_lt_of_le L.pos with he|he
  · exact L.period_one he.symm g
  exact L.period_succ hr (k := L.k-1) (by omega) (by omega) g

#print axioms value_diff
#print axioms shift_value_of_cross
#print axioms period_value_of_cross
end Test
end Cyclic.Orders.Nil.Balance
