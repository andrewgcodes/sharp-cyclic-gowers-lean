import SharpCoordConditionalDefs
import SharpNetworkModeRank

/-! The sixteen fibre masses are indexed by the actual vertices of the
active extension. Passing from integral lifts to the vertices changes the
edge label by an element of the image lattice, which vanishes on the kernel. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (f : G.Space → ℂ) (χ : Z (count G 3)) (U : Split (M G χ))

lemma active_lift {m r : ℕ} {N : Matrix (Fin m) (Fin r) ℤ} (z : Star.Param (Ext N))
    (w : Vtx) : Ext.lift N (activeAt z w,labelAt z w) = Reflect.vertex z w := by
  have he : (activeAt z w,labelAt z w) =
      Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i)) (Ext.sectionRep z.1) w := by
    apply Prod.ext <;>
      simp only [activeAt,labelAt,Gowers.vertex,Prod.fst_add,Prod.snd_add,Prod.fst_sum,
        Prod.snd_sum,Ext.sectionRep]
  rw [he]
  simp only [Gowers.vertex,Reflect.vertex,map_add,map_sum,Ext.lift_sectionRep]

lemma Fmode_cell (a : Act G χ) (l : Label G) (s : Passive G χ) :
    ‖Fmode G f χ U a l (Ext.rep s)‖ =
      ‖cellMode G f χ (U.extEquiv.symm (Ext.lift U.active (a,l),s))‖ := by
  have he := U.ext_lift_symm a (Ext.rep s) l
  rw [Ext.torus_rep] at he
  rw [Fmode_norm,cellMode_norm,he,mode_norm_lift]

lemma Fmode_mass (a : Act G χ) (l : Label G) :
    Twist.volumeMass (Fmode G f χ U a l) = p G f χ U (Ext.lift U.active (a,l)) := by
  rw [Twist.volumeMass,Twist.moment16,p_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s =>
    congrArg (fun x : ℝ => x ^ ((16:ℝ)/5)) (Fmode_cell G f χ U a l s))

lemma family_mass (z : Star.Param (Ext U.active)) (w : Vtx) :
    Twist.volumeMass (family G f χ U z w) = p G f χ U (Reflect.vertex z w) := by
  rw [family,Fmode_mass,active_lift]

theorem family_majorant (z : Star.Param (Ext U.active)) :
    Twist.majorant (family G f χ U z) = Star.bound (p G f χ U) z := by
  rw [Twist.majorant,Star.bound_formula (p_nonneg G f χ U)]
  simp_rw [family_mass,Reflect.point_eq]
  exact Reflect.toStar.prod_comp (fun j => (p G f χ U (Star.point j z))^((5:ℝ)/16))

lemma rat_M (n : Z (count G 1)) :
    rat (M G χ *ᵥ n) = Mrat G χ (rat n) := by
  exact funext <| (Int.castRingHom ℚ).map_mulVec (M G χ) n

lemma active_carry (x y : Ext U.active) :
    ∃ n : VecQ (count G 1),
      rat x.label - rat (x+y).label = rat (x.label - (x.label + y.label)) + Mrat G χ n := by
  let k := Ext.carry x.base y.base
  let u := U.intEquiv.symm (k,0)
  have he : M G χ *ᵥ u = U.active *ᵥ k := U.inverse_factor _ _
  refine ⟨rat u,?_⟩
  rw [← rat_M,he,Ext.add_label]
  funext i
  simp only [rat,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,k]
  ring

lemma edge_rank (z : Star.Param (Ext U.active)) :
    (twistMatrix G χ U (labelAt z ∅) - twistMatrix G χ U (labelAt z {0})).rank =
      Nil.rankOn (Mrat G χ).ker
        (form G (rat z.1.label - rat (z.1+z.2.1).label)) := by
  obtain ⟨n,he⟩ := active_carry G χ U z.1 z.2.1
  have h0 : labelAt z ∅ = z.1.label := by simp [labelAt,Gowers.vertex]
  have h1 : labelAt z {0} = z.1.label + z.2.1.label := by
    simp [labelAt,Gowers.vertex,Reflect.dirs]
  rw [rank_diff,h0,h1,he,Nil.rankOn,Nil.rankOn,coset_invariance]

#print axioms active_lift
#print axioms family_majorant
#print axioms edge_rank
end Cyclic.Sharp.Vertical.Mode
