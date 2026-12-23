import OrdersGowersHaarBool
import OrdersNetworkHaar

/-! The displacement group is the closed subgroup of the larger real
cube group which is trivial on the lower face. Decode its upper face
to act by left multiplication on the space of configurations. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)

open Sampling

def realChart (g : (cubeModel G a).Point) : Vertex a → Vec d :=
  decode G a ((cubeModel G a).ofVec.symm g)

lemma realChart_cube (g : (cubeModel G a).Point) : G.Cube (G.realChart g) :=
  decode_cube _ _ _

lemma realChart_continuous (w : Vertex a) :
    Continuous (fun g : (cubeModel G a).Point => G.realChart g w) := by
  have hc : Continuous (cubeModel G a).ofVec.symm := continuous_id
  apply continuous_pi
  intro j
  unfold realChart decode
  apply continuous_finsetSum
  intro s _
  exact ((continuous_apply (key G a j s)).comp hc).mul continuous_const

lemma realChart_one (w : Vertex a) :
    G.realChart (1 : (cubeModel G a).Point) w = 0 := (ev G a w).zero

lemma realChart_mul (g h : (cubeModel G a).Point) (w : Vertex a) :
    G.realChart (g*h) w = G.mul (G.realChart g w) (G.realChart h w) :=
  (ev G a w).mul _ _

lemma realChart_inv (g : (cubeModel G a).Point) (w : Vertex a) :
    G.realChart g⁻¹ w = G.inv (G.realChart g w) :=
  (ev G a w).inv _

variable (i : Fin (a+1))

def displacements : Subgroup (cubeModel G (a+1)).Point where
  carrier := {g | ∀ w, G.realChart g (lower i w) = 0}
  one_mem' w := G.realChart_one _
  mul_mem' {g h} hg hh w := by rw [G.realChart_mul,hg w,hh w,G.zero_mul]
  inv_mem' {g} hg w := by rw [G.realChart_inv,hg w,G.inv_zero]

lemma displacements_closed :
    IsClosed (G.displacements i : Set (cubeModel G (a+1)).Point) := by
  change IsClosed {g : (cubeModel G (a+1)).Point | ∀ w, G.realChart g (lower i w) = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun w => isClosed_eq (G.realChart_continuous _) continuous_const

instance displacements_locallyCompact : LocallyCompactSpace (G.displacements i) := by
  let : LocallyCompactSpace (cubeModel G (a+1)).Point :=
    inferInstanceAs (LocallyCompactSpace (Vec (dim G (a+1))))
  exact (G.displacements_closed i).isClosedEmbedding_subtypeVal.locallyCompactSpace

def displacement (g : G.displacements i) : Vertex a → Vec d :=
  G.realChart g.val ∘ upper i

lemma displacement_shifted (g : G.displacements i) :
    G.Shifted a (G.displacement i g) := G.shifted_of_zero i (G.realChart_cube _) g.property

lemma displacement_cube (g : G.displacements i) :
    G.Cube (G.displacement i g) := G.cube_upper i (G.realChart_cube _)

lemma displacement_exists (c : Vertex a → Vec d) (hc : G.Shifted a c) :
    ∃ g : G.displacements i, G.displacement i g = c := by
  let p := fun t => if i ∈ t then c (eraseAt i t) else 0
  have hp : G.Cube p := by
    apply (G.cube_iff _).mpr
    intro j
    simpa only [p,ite_apply,Pi.zero_apply] using! poly_upper i (G.positive j) (hc j)
  let v := (cubeModel G (a+1)).ofVec (encode G (a+1) p)
  have he : G.realChart v = p := decode_encode _ _ hp
  have hv : v ∈ G.displacements i := by
    intro w
    rw [he]
    simp [p]
  refine ⟨⟨v,hv⟩,?_⟩
  funext w
  change G.realChart v (upper i w) = _
  rw [he]
  simp [p]

def move (g : G.displacements i) (x : Vertex a → G.Space) : Vertex a → G.Space :=
  fun w => G.leftAction (G.displacement i g w) (x w)

lemma move_continuous :
    Continuous (Function.uncurry (G.move i)) := by
  apply continuous_pi
  intro w
  have h : Continuous (fun z : G.displacements i × (Vertex a → G.Space) =>
      G.displacement i z.1 w) :=
    (G.realChart_continuous (upper i w)).comp (continuous_subtype_val.comp continuous_fst)
  exact G.continuous_action.comp (h.prodMk ((continuous_apply w).comp continuous_snd))

lemma move_mul (g h : G.displacements i) (x : Vertex a → G.Space) :
    G.move i (g*h) x = G.move i g (G.move i h x) := by
  funext w
  change G.leftAction (G.realChart (g.val*h.val) (upper i w)) (x w) = _
  rw [G.realChart_mul]
  exact mul_smul (G.ofVec _) (G.ofVec _) (x w)

lemma left_side_cube (g : G.displacements i) :
    ∃ c : Vertex (a+1) → Vec d, G.Cube c ∧
      (∀ w, c (lower i w) = G.displacement i g w) ∧ (∀ w, c (upper i w) = 0) := by
  refine ⟨_,(G.cube_repeat i (G.displacement_cube i g)).mul (G.realChart_cube g.val).inv,?_,?_⟩
  · intro w
    simp only [Function.comp_apply,eraseAt_lower,g.property w,G.inv_zero,G.mul_zero]
  · intro w
    simp only [Function.comp_apply,eraseAt_upper,displacement,G.mul_inv]

#print axioms displacement_shifted
#print axioms displacement_exists
#print axioms left_side_cube

end Cyclic.Orders.Nil.Model
end
