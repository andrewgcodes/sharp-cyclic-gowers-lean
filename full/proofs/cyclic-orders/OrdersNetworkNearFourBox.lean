import OrdersNetworkNearFourGreedy
import Mathlib.Data.Int.Interval

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

variable {d e : ℕ}

def box (P : Fin d → G) (r : ℕ) (x : G) :=
  ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ r) ∧ x = ev P z

def joint (P : Fin d → G) (W : Fin e → G) (r : ℕ) (v : G) :=
  ∃ x y, box P r x ∧ box W r y ∧ x+y=v

section
omit [Fintype G]

lemma add_box (P : Fin d → G) : Additive (box P) := by
  refine ⟨fun r => ⟨0,by simp,by simp [ev]⟩,?_,?_⟩
  · rintro r s h x ⟨z,hz,he⟩
    exact ⟨z,fun i => (hz i).trans h,he⟩
  · rintro r s x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz i) (hw i)),
      by simp only [ev,Pi.add_apply,add_smul,sum_add_distrib]⟩

lemma add_joint (P : Fin d → G) (W : Fin e → G) : Additive (joint P W) := by
  have h := add_box P
  have k := add_box W
  refine ⟨fun r => ⟨0,0,h.1 r,k.1 r,zero_add _⟩,?_,?_⟩
  · rintro r s hrs z ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,h.2.1 hrs x hx,k.2.1 hrs y hy,rfl⟩
  · rintro r s u v ⟨x,y,hx,hy,rfl⟩ ⟨x',y',hx',hy',rfl⟩
    exact ⟨_,_,h.2.2 hx hx',k.2.2 hy hy',add_add_add_comm _ _ _ _⟩

end

private abbrev Digit (n : ℕ) := ↥(Icc (-(2:ℤ)^n) ((2:ℤ)^n))

private lemma digit_card (n : ℕ) : Fintype.card (Digit n) ≤ 2^(n+2) := by
  rw [Fintype.card_coe,Int.card_Icc,Int.toNat_le]
  push_cast
  rw [pow_add]
  linarith only [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=n)]

lemma entropy_box {P : Fin d → G} (h : Supported Z (box P (2^n))) :
    Z.H ≤ ((n:ℝ)+2)*d := by
  let read := fun z : Fin d → Digit n => ev P (fun i => (z i).val)
  have hd (x : G) : ∃ z : Fin d → Digit n, 0 < Z.mass x → read z = x := by
    by_cases hx : 0 < Z.mass x
    · obtain ⟨w,hw,he⟩ := h x hx
      have hw' (i) : |w i| ≤ (2:ℤ)^n := by rw [Int.abs_eq_natAbs];exact_mod_cast hw i
      exact ⟨fun i => ⟨w i,mem_Icc.mpr (abs_le.mp (hw' i))⟩,fun _ => he.symm⟩
    exact ⟨fun _ => ⟨0,mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩⟩,
      fun e => (hx e).elim⟩
  choose code hc using hd
  have hu : (Z.map code).map read = Z := by
    rw [Law.map_map]
    exact (Z.map_congr (Y:=fun x => x) hc).trans Z.map_id
  have he : Z.H ≤ Real.log (Fintype.card (Fin d → Digit n)) := by
    calc Z.H = ((Z.map code).map read).H := congrArg Law.H hu.symm
         _ ≤ _ := (ent_map_le _ _).trans (Z.map code).H_card
  have hi : Nonempty (Fin d → Digit n) := ⟨code 0⟩
  have hh : Fintype.card (Fin d → Digit n) ≤ 2^((n+2)*d) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (digit_card n) _
  apply (he.trans (Real.log_le_log (by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr hh))).trans
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact mul_le_of_le_one_right (by positivity) (by linarith)

lemma entropy_joint {P : Fin d → G} {W : Fin e → G} (h : Supported Z (joint P W (2^n))) :
    Z.H ≤ ((n:ℝ)+2)*(d+e) := by
  have hs : Supported Z (box (Fin.append P W) (2^n)) := by
    intro x hx
    obtain ⟨u,v,hu,hv,rfl⟩ := h x hx
    exact IBox.append (P:=P) (W:=W) (b:=n) hu hv
  simpa only [Nat.cast_add] using entropy_box hs

#print axioms entropy_box
#print axioms entropy_joint
end Mask
end Cyclic.Orders.NearFour
end
