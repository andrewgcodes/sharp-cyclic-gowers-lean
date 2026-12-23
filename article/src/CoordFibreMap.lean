import CoordFibreHeight
import CoordFibreDefs

/-! Polynomiality on the full base and time product, with arbitrary inserted axis. -/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution Finset
open Gowers.Glue (X)
set_option autoImplicit false
variable {d a p j : ℕ} [NeZero p]

def time (y : ZMod p) : ℝ := y.val / (p : ℝ)

lemma time_range (y : ZMod p) : 0 ≤ time y ∧ time y < 1 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine ⟨by unfold time; positivity,(div_lt_one hp).mpr ?_⟩
  exact_mod_cast y.val_lt

lemma time_cast (n : ℕ) : IsZ (time (n : ZMod p) - (n:ℝ) / p) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine ⟨-(↑(n / p) : ℤ),?_⟩
  rw [time,ZMod.val_natCast,← sub_div,div_eq_iff hp]
  have he : ((n%p:ℕ):ℝ) + p * ((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n p
  rw [Int.cast_neg,Int.cast_natCast]
  linarith

def omitAxis (i : Fin (j+1)) : X p (j+1) →+ X p j :=
  AddMonoidHom.mk' (fun x => i.removeNth (α := fun _ => ZMod p) x) (fun _ _ => rfl)

lemma time_affine (i : Fin (j+1)) (x : X p (j+1)) (h : Fin a → X p (j+1)) :
    ∃ t : Vertex a → ℝ, BoolPoly 1 t ∧ ∀ s, IsZ (time (affine x h s i) - t s) := by
  let n : Vertex a → ℕ := fun s => (x i).val + ∑ u ∈ s, (h u i).val
  have hn (s) : (n s : ZMod p) = affine x h s i := by
    simp [n,affine,Finset.sum_apply]
  refine ⟨fun s => (n s : ℝ) / p,?_,fun s => by rw [← hn]; exact time_cast _⟩
  have hb := (BoolPoly.affine_poly ((x i).val : ℤ) (fun u => ((h u i).val : ℤ))).scale
    ((p:ℝ)⁻¹)
  simpa [n,affine,div_eq_inv_mul] using hb

namespace Base
variable (Y : Base d)

def point (D : Vec d) (t : ℝ) (g : Vec d) := Y.pack (Y.lift D t g)

lemma point_mul (D : Vec d) (t s : ℝ) (g h : Vec d) :
    Y.H.mul (Y.point D t g) (Y.point D s h) = Y.point D (t+s) (Y.G.mul g h) := by
  rw [point,point,point,pack_mul,lift_mul]

lemma point_int {D : Vec d} (hD : integral D) {t : ℝ} {g} (ht : IsZ t) (hg : integral g) :
    integral (Y.point D t g) := by
  rw [point,Y.int_iff,read_pack]
  exact Y.lift_int hD ht hg

lemma point_mod {D : Vec d} (hD : integral D) {t s : ℝ} {g h} (ht : IsZ (s-t))
    (hg : Y.G.EquivMod g h) : Y.H.EquivMod (Y.point D t g) (Y.point D s h) := by
  obtain ⟨l,hl,rfl⟩ := Model.equiv_iff.mp hg
  exact Model.equiv_iff.mpr ⟨_,Y.point_int hD ht hl,by rw [point_mul,add_sub_cancel]⟩

def inject {D : Vec d} (hD : integral D) : Model.Hom Y.G Y.H where
  toFun g := Y.point D 0 g
  mul g h := by rw [point_mul,zero_add]
  lattice _ hg := Y.point_int hD IsZ.zero hg
  level n g hg := by
    unfold Model.level
    refine Y.all_keys ?_
    intro s hs
    rw [H_weight] at hs
    rw [point,pack_key]
    cases s with
    | time => rfl
    | base i => exact hg i hs
    | a i => exact congrFun (Y.T_high (Y.G.level_mono hs hg) D) i
    | linZ _ | linX _ | unit => simp [Elt.get,lift]
    | linT =>
      have he : g = 0 := funext fun i => hg i ((Y.low i).trans_lt hs)
      simp [Elt.get,lift,he]

lemma time_cube (D : Vec d) {t : Vertex a → ℝ} (ht : BoolPoly 1 t) :
    Y.H.Cube (fun u => Y.point D (t u) 0) := by
  apply (Y.H.cube_iff _).mpr
  refine Y.all_keys ?_
  intro s
  simp only [H_weight,point,pack_key]
  cases s with
  | time => exact ht
  | linZ i =>
    simp only [Elt.get,lift,Pi.smul_apply,smul_eq_mul,mul_comm _ (D i)]
    exact ht.scale _
  | _ =>
    simp only [Elt.get,lift,Y.zero_T,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero,
      dot_zero,show Y.x 0 = 0 from hor_zero _]
    exact BoolPoly.const 0

def map (D : Vec d) (i : Fin (j+1)) (r : X p j → Vec d) (x : X p (j+1)) :=
  Y.point D (time (x i)) (r (omitAxis i x))

omit [NeZero p] in
lemma map_axis (D : Vec d) (i : Fin (j+1)) (r : X p j → Vec d) (a : X p j) (y : ZMod p) :
    Y.map D i r (Gowers.Glue.axis i a y) = Y.point D (time y) (r a) := by
  unfold map Gowers.Glue.axis
  rw [Fin.insertNth_apply_same]
  change Y.point _ _ (r (i.removeNth (α := fun _ => ZMod p) (i.insertNth y a))) = _
  rw [Fin.removeNth_insertNth]

theorem polynomial {D : Vec d} (hD : integral D) (i : Fin (j+1)) {r : X p j → Vec d}
    (hr : Y.G.Polynomial r) : Y.H.Polynomial (Y.map D i r) := by
  intro a x h
  have h' : Y.G.Polynomial (fun y => r (omitAxis i y)) := by
    simpa using hr.comp_add (omitAxis (p := p) i) 0
  obtain ⟨c,hc,he⟩ := h' a x h
  obtain ⟨t,ht,ht'⟩ := time_affine i x h
  have hv := (Y.time_cube D ht).mul ((Y.inject hD).cube hc)
  refine ⟨_,hv,fun u => ?_⟩
  change Y.H.EquivMod (Y.H.mul (Y.point D (t u) 0) (Y.point D 0 (c u))) _
  rw [Y.point_mul,add_zero,Y.G.zero_mul]
  exact Y.point_mod hD (ht' u) (he u)

#print axioms polynomial
end Base
end Cyclic.Coord.Fibre
