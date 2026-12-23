import OrdersCoordGeometry
import OrdersCoordNearFourCandidate
import OrdersUnitsNearFourGateDefs
import OrdersDescentNearFourDefs
import OrdersPromoteNearFourDefs
import OrdersFibreNearFourDefs

/-! A bounded candidate is a visible lift and a hidden lift over that
visible point. Integer parts encode them injectively in a finite box
even when the coefficients of the shear are arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open scoped Classical
set_option autoImplicit false
variable {r s p m : ℕ} (G : Gate r s)

abbrev Point (r s : ℕ) := Vec r × Vec s

def Admits (v : Vec r) (a : Point r s) :=
  Nil.integral (a.1-v) ∧ Nil.integral (a.2-G.J a.1)

lemma sep {v : Vec r} {a b : Point r s} (ha : G.Admits v a) (hb : G.Admits v b)
    (h : ‖a-b‖ < 1) : a = b := by
  rw [Prod.norm_def,max_lt_iff] at h
  have hs : a.1 = b.1 := by
    have hi := ha.1.sub hb.1
    rw [sub_sub_sub_cancel_right] at hi
    exact sub_eq_zero.mp (Nil.integral_small hi h.1)
  have hi := ha.2.sub hb.2
  rw [hs,sub_sub_sub_cancel_right] at hi
  exact Prod.ext hs (sub_eq_zero.mp (Nil.integral_small hi h.2))

def Entry (N : ℕ) (v : Vec r) :=
  {a : Point r s // G.Admits v a ∧ ‖a‖ ≤ 2*(2:ℝ)^N+1}

private def digit (N : ℕ) (x : ℝ) (h : |x| ≤ 2*(2:ℝ)^N+1) : Fin (2^(N+3)) :=
  ⟨(⌊x⌋+(2*(2:ℤ)^N+1)).toNat,by
    have hu : ⌊x⌋ ≤ 2*(2:ℤ)^N+1 := by
      exact_mod_cast (Int.floor_le x).trans (le_trans (le_abs_self x) h)
    have h1 : 1 ≤ (2:ℤ)^N := one_le_pow₀ (by norm_num)
    have hlo : -(2*(2:ℤ)^N+1) ≤ ⌊x⌋ := by
      rw [Int.le_floor]; push_cast; exact (abs_le.mp h).1
    rw [Int.toNat_lt (by omega)]
    push_cast
    rw [pow_add]
    omega⟩

private lemma digit_eq {N : ℕ} {x y : ℝ} {hx : |x| ≤ 2*(2:ℝ)^N+1}
    {hy : |y| ≤ 2*(2:ℝ)^N+1} (h : digit N x hx = digit N y hy) : |x-y| < 1 := by
  have lo (z : ℝ) (hz : |z| ≤ 2*(2:ℝ)^N+1) : -(2*(2:ℤ)^N+1) ≤ ⌊z⌋ := by
    rw [Int.le_floor]; push_cast
    exact (abs_le.mp hz).1
  have he := congrArg Fin.val h
  simp only [digit] at he
  have hf : ⌊x⌋ = ⌊y⌋ := by have := lo x hx; have := lo y hy; omega
  have h' : (⌊x⌋ : ℝ) = (⌊y⌋ : ℝ) := congrArg Int.cast hf
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,Int.lt_floor_add_one y]

private def code (N : ℕ) (v : Vec r) (a : G.Entry N v) :
    (Fin r → Fin (2^(N+3))) × (Fin s → Fin (2^(N+3))) :=
  (fun i => digit N (a.val.1 i) ((Nil.abs_coord_le _ i).trans
    ((norm_fst_le a.val).trans a.property.2)),
   fun i => digit N (a.val.2 i) ((Nil.abs_coord_le _ i).trans
    ((norm_snd_le a.val).trans a.property.2)))

private lemma code_inj (N : ℕ) (v : Vec r) : Function.Injective (G.code N v) := by
  intro a b h
  simp only [code] at h
  refine Subtype.ext (G.sep a.property.1 b.property.1 ?_)
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · apply (pi_norm_lt_iff (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact digit_eq
      (hx := (Nil.abs_coord_le _ i).trans ((norm_fst_le a.val).trans a.property.2))
      (hy := (Nil.abs_coord_le _ i).trans ((norm_fst_le b.val).trans b.property.2))
      (congrFun (congrArg Prod.fst h) i)
  apply (pi_norm_lt_iff (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact digit_eq
    (hx := (Nil.abs_coord_le _ i).trans ((norm_snd_le a.val).trans a.property.2))
    (hy := (Nil.abs_coord_le _ i).trans ((norm_snd_le b.val).trans b.property.2))
    (congrFun (congrArg Prod.snd h) i)

instance entryFinite (N : ℕ) (v : Vec r) : Fintype (G.Entry N v) :=
  Fintype.ofInjective _ (G.code_inj N v)

lemma entry_card (N : ℕ) (v : Vec r) : Fintype.card (G.Entry N v) ≤ 2^((N+3)*(r+s)) := by
  apply (Fintype.card_le_of_injective _ (G.code_inj N v)).trans_eq
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,pow_mul,pow_add _ r s]

def candidate (N : ℕ) (hm : (N+3)*(r+s) ≤ m) (v : Vec r) : Candidate m where
  I := G.Entry N v
  card := (G.entry_card N v).trans (Nat.pow_le_pow_right (by decide) hm)
  y a := ‖a.val‖
  α a := G.α a.val.1 a.val.2

theorem witness (N : ℕ) (hm : (N+3)*(r+s) ≤ m) (v x : Vec r) (y : Vec s)
    (hx : Nil.integral (x-v)) (hy : Nil.integral (y-G.J x))
    (hb : ‖x‖ ≤ (2:ℝ)^N) (hc : ‖y‖ ≤ (2:ℝ)^N) :
    ∃ i, (G.candidate N hm v).y i ≤ (2:ℝ)^N ∧ (G.candidate N hm v).α i = G.α x y := by
  have h : ‖(x,y)‖ ≤ (2:ℝ)^N := max_le hb hc
  let a : G.Entry N v := ⟨(x,y),⟨hx,hy⟩,h.trans (by linarith [norm_nonneg (x,y)])⟩
  exact ⟨a,h,rfl⟩

def input (v : Vec r) (t : ZMod p) : Vec (r+1) := Fin.cons ((t.val:ℝ)/p) v

def gap (v : Vec r) (t : ZMod p) (w : Vec r) (u : ZMod p) : ℝ :=
  ((shear (r+1) s).model 1).dist (G.toShearHom.atOne (input v t)) (G.toShearHom.atOne (input w u))

#print axioms entry_card
#print axioms witness
end Cyclic.Orders.NearFour.Gate
