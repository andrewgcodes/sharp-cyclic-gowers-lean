import SharpGowersPairSync
import SharpDescentBalanceDefs
import SharpGowersTwistFourier

/-! A pure character cancels against its conjugate on the diagonal.
The product therefore descends as a jointly continuous family. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)

open UnitAddTorus

def product (f : Regular.Readout G) (a x y : Vec d) :=
  conj (f (G.project x)) * f (G.project (G.mul a y))

def faces (f : Regular.Readout G) (a : Vec d) (v : Vec (dim G k)) :=
  product G f a (base G k v) (tip G k v)

variable {G k}
variable {l : Z (count G k)} {f : Regular.Readout G}
variable (hk : k=2 ∨ k=3) (hd : degree G k) (hf : Pure G k l f)

include hd hf in
lemma product_shift (a x y : Vec d) (b : Vec (count G k)) :
    product G f a x (G.mul (lift G k b) y) =
      mFourier l (Ext.torus b) * product G f a x y := by
  have he : G.mul a (G.mul (lift G k b) y) = G.mul (lift G k b) (G.mul a y) := by
    rw [← G.assoc, (central G hd b a).2,← (central G hd b a).1,G.assoc]
  rw [product,he,← Model.leftAction_project,hf,product]
  ring

include hk hd hf in
lemma faces_encode (a : Vec d) {x y : Vec d} (hs : Sync G x y) :
    faces G k f a (encode G k x y) = product G f a x y := by
  obtain ⟨b,hx,hy⟩ := diagonal G k hk hd hs
  let v := encode G k x y
  have h1 : x = G.mul (lift G k b) (base G k v) := hx
  have h2 : y = G.mul (lift G k b) (tip G k v) := hy
  change product G f a (base G k v) (tip G k v) = product G f a x y
  conv_rhs => rw [h1,h2,product_shift hd hf,product,← Model.leftAction_project,hf,map_mul]
  have hu : mFourier l (Ext.torus b) * conj (mFourier l (Ext.torus b)) = 1 := by
    rw [Complex.mul_conj',Twist.m_norm,Complex.ofReal_one,one_pow]
  unfold product
  linear_combination -conj (f (G.project (base G k v))) *
    f (G.project (G.mul a (tip G k v))) * hu

include hk hd hf in
lemma faces_equiv (a : Vec d) {u v : Vec (dim G k)} (he : (model G k).EquivMod u v) :
    faces G k f a u = faces G k f a v := by
  obtain ⟨w,hw,rfl⟩ := Model.equiv_iff.mp he
  have hx := G.project_eq.mpr (G.equiv_mul (base_int G k hw) (base G k u))
  have hy := G.project_eq.mpr ((G.equiv_mul (tip_int G k hw) (tip G k u)).mul_left a)
  have hp := encode_mul G k (sync G k u) (sync G k w)
  rw [encode_base_tip,encode_base_tip] at hp
  rw [← hp,faces_encode hk hd hf _ (sync_mul G (sync G k u) (sync G k w)),
    product,← hx,← hy]
  rfl

variable (G k)
lemma back_continuous : Continuous (back G k) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < extra G k
  · simp only [back,dif_pos h]
    exact continuous_apply _
  · simp only [back,dif_neg h]
    exact continuous_const

lemma faces_continuous (F : Regular.Readout G) :
    Continuous (Function.uncurry (faces G k F)) := by
  have hm (u : ℕ) : Continuous (fun v => part G u (front G k v)) :=
    ((part G u).comp (front G k)).continuous_of_finiteDimensional
  have hp := (split G).symm.toLinearMap.continuous_of_finiteDimensional
  have hx : Continuous (base G k) :=
    hp.comp ((hm 1).prodMk ((back_continuous G k).prodMk continuous_const))
  have hy : Continuous (tip G k) :=
    hp.comp ((hm 1).prodMk (((back_continuous G k).add (hm 2)).prodMk (hm 3)))
  exact (Complex.continuous_conj.comp ((F.continuous.comp G.project_continuous).comp
    (hx.comp continuous_snd))).mul ((F.continuous.comp G.project_continuous).comp
    (G.continuous_mul.comp (continuous_fst.prodMk (hy.comp continuous_snd))))

lemma prod_project {n : ℕ} (H : Model n) :
    Topology.IsQuotientMap (Prod.map (id : Vec d → Vec d) H.project) := by
  have ho : IsOpenMap H.project :=
    QuotientGroup.isOpenMap_coe (G := H.Point) (N := H.lattice)
  exact (IsOpenMap.id.prodMap ho).isQuotientMap (continuous_id.prodMap H.project_continuous)
    (Function.surjective_id.prodMap H.project_surjective)

variable {G k}
def output (hk : k=2 ∨ k=3) (hd : degree G k) (hf : Pure G k l f) :
    C(Vec d × (model G k).Space,ℂ) where
  toFun p := Quotient.lift (fun v : (model G k).Point => faces G k f p.1 v)
    (fun _ _ he => faces_equiv hk hd hf _ (QuotientGroup.leftRel_apply.mp he)) p.2
  continuous_toFun := (prod_project (d := d) (model G k)).continuous_iff.mpr
    (faces_continuous G k f)

include hk hd hf in
lemma output_encode (a : Vec d) {x y : Vec d} (hs : Sync G x y) :
    (output hk hd hf).curry a ((model G k).project (encode G k x y)) = product G f a x y :=
  faces_encode hk hd hf a hs

#print axioms output
#print axioms output_encode

end Cyclic.Sharp.Balance.Pair
end
