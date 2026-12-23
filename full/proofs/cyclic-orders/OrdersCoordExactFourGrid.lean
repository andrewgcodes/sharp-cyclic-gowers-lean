import CoordGeometry
import OrdersCoordExactFourDefs
import OrdersBracketNearFourLattice
import OrdersUnitsExactFourDefs

/-! The simultaneous lift lattice. Keeping the common residue in
the definition handles repeated frequencies and arbitrary relations. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Finset Module
set_option autoImplicit false
variable {p m r : ℕ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}

abbrev Space (m r : ℕ) := Vec m × Vec r

def paired (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) : AddSubgroup (Space m r) where
  carrier := {x | ∃ y, (y,x.1) ∈ ShortGrid.graph γ ∧ (y,x.2) ∈ ShortGrid.graph χ}
  zero_mem' := ⟨0,(ShortGrid.graph γ).zero_mem,(ShortGrid.graph χ).zero_mem⟩
  add_mem' := by
    rintro x z ⟨y,ha,hb⟩ ⟨w,hc,hd⟩
    exact ⟨y+w,(ShortGrid.graph γ).add_mem ha hc,(ShortGrid.graph χ).add_mem hb hd⟩
  neg_mem' := by
    rintro x ⟨y,ha,hb⟩
    exact ⟨-y,(ShortGrid.graph γ).neg_mem ha,(ShortGrid.graph χ).neg_mem hb⟩

def lattice (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) : Submodule ℤ (Space m r) :=
  (paired γ χ).toIntSubmodule

lemma int_mem {x : Space m r} (hl : Coord.integral x.1) (hv : Coord.integral x.2) :
    x ∈ lattice γ χ := by
  have h {k : ℕ} (δ : Fin k → ZMod p) (z : Vec k) (hz : Coord.integral z) :
      ((0:ZMod p), z) ∈ ShortGrid.graph δ := by
    intro i
    obtain ⟨a,ha⟩ := hz i
    exact ⟨p*a,by simp [ha],by simp⟩
  exact ⟨0,h _ _ hl,h _ _ hv⟩

variable [NeZero p]

lemma finite (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (R : ℝ) :
    {x : Space m r | x ∈ lattice γ χ ∧ ‖x‖ ≤ R}.Finite := by
  refine ((ShortGrid.finite_ball γ R).prod (ShortGrid.finite_ball χ R)).subset ?_
  rintro x ⟨hx,hr⟩
  obtain ⟨t,h₁,h₂⟩ := hx
  exact ⟨⟨ShortGrid.mem_lattice.mpr ⟨t,h₁⟩,(norm_fst_le _).trans hr⟩,
    ⟨ShortGrid.mem_lattice.mpr ⟨t,h₂⟩,(norm_snd_le _).trans hr⟩⟩

lemma graph_iff {x : Vec m} {t : ZMod p} :
    (t,x) ∈ ShortGrid.graph γ ↔ Congruent γ t x := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  constructor
  · intro h i
    obtain ⟨z,hz,he⟩ := h i
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (↑(γ i*t).val) z p).mp (by simpa using he.symm)
    have hk' : (z:ℝ) - ((γ i*t).val:ℝ) = p*(k:ℝ) := by exact_mod_cast hk
    refine ⟨k,mul_left_cancel₀ hp ?_⟩
    rw [mul_sub,mul_div_cancel₀ _ hp,hz,hk']
  intro h i
  obtain ⟨z,hz⟩ := h i
  refine ⟨(↑(γ i*t).val:ℤ) + p*z,?_,by simp⟩
  change (p:ℝ)*x i = _
  rw [sub_eq_iff_eq_add.mp hz,mul_add,mul_div_cancel₀ _ hp]
  push_cast
  ring

lemma pair_mem {l : Vec m} {v : Vec r} {t : ZMod p}
    (hl : Congruent γ t l) (hv : Congruent χ t v) : (l,v) ∈ lattice γ χ :=
  ⟨t,graph_iff.mpr hl,graph_iff.mpr hv⟩

omit [NeZero p] in
lemma centered {t : ZMod p} {l : Vec m} (hl : Congruent γ t l) (hb : ‖l‖ < 1/2) :
    l = fun i => center (γ i*t) := by
  ext i
  obtain ⟨z,hz⟩ := hl i
  obtain ⟨w,hw⟩ := center_congruent (γ i*t)
  have h₁ := abs_lt.mp ((Coord.abs_coord_le l i).trans_lt hb)
  have h₂ := abs_le.mp (center_bound (γ i*t))
  have hz' : (w:ℝ)-1 < z := by linarith
  have hw' : (z:ℝ)-1 < w := by linarith
  have h₃ : w-1 < z := by exact_mod_cast hz'
  have h₄ : z-1 < w := by exact_mod_cast hw'
  rw [show z = w by omega] at hz
  exact sub_left_inj.mp (hz.trans hw.symm)

lemma small {W : ℝ} {x : Space m r} (hW : W < 1/2)
    (hx : x ∈ lattice γ χ) (hb : ‖x‖ ≤ W) : smallActive γ χ W x.1 := by
  obtain ⟨y,ha,hc⟩ := hx
  have h₁ := (norm_fst_le _).trans hb
  have h₂ := (norm_snd_le _).trans hb
  have e₁ := centered (graph_iff.mp ha) (h₁.trans_lt hW)
  have e₂ := centered (graph_iff.mp hc) (h₂.trans_lt hW)
  refine ⟨y,fun i => ?_,fun i => ?_,e₁⟩
  · exact (congrArg abs (congrFun e₁ i).symm).trans_le ((Coord.abs_coord_le _ i).trans h₁)
  exact (congrArg abs (congrFun e₂ i).symm).trans_le ((Coord.abs_coord_le _ i).trans h₂)

#print axioms pair_mem
#print axioms small
end Cyclic.Orders.NearFour.Exact.Grid
