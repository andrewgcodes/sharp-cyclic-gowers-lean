import OrdersUnitsTransOrbit
import OrdersCoordCoherent

/-! Project the moderate coherent cube of the translation group.
For each vertex, transport the integral right change back to raw
coordinates, retaining every maximal-weight coefficient. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin
open Nil.Quant (Coeff Whole act)
open scoped Classical
set_option autoImplicit false
variable {d D k : ℕ} {G : Model d} (h : G.step < D)

def modulePart (x : Vec (dim G)) := coeff G D ((raw h).encode x)

lemma modulePart_mul (x y : Vec (dim G)) :
    modulePart h ((group h).mul x y) =
      modulePart h x + act G ((proj h).toFun x) (modulePart h y) := by
  rw [modulePart,Raw.encode_mul]
  exact coeff_op _ _ _ _

lemma modulePart_pair (x : Vec d) (a : Coeff G) : modulePart h (pair h x a) = a := by
  rw [modulePart,pair_encode,coeff_pack]

lemma proj_pair (x : Vec d) (a : Coeff G) : (proj h).toFun (pair h x a) = x := by
  rw [proj]
  simp only [pair_encode,base_pack]

lemma point_identity (x : Vec (dim G)) (r : Vec d) (a : Coeff G)
    (z : Vec (dim G)) (hz : (group h).mul x z = pair h r a) :
    r = G.mul ((proj h).toFun x) ((proj h).toFun z) ∧
    (∀ i, grade G i = G.step → modulePart h x i + modulePart h z i = a i) ∧
    readout h (pair h r a) =
      Quant.read G (modulePart h x) 0 + Quant.read G (modulePart h z) ((proj h).toFun x) := by
  have hm := modulePart_mul h x z
  rw [hz,modulePart_pair] at hm
  refine ⟨by rw [← (proj h).mul,hz,proj_pair],?_,?_⟩
  · intro i hi
    have he := congrFun hm i
    rw [Pi.add_apply,Quant.act_top _ _ _ _ (not_lt.mpr hi.ge)] at he
    exact he.symm
  change Quant.read G (modulePart h (pair h r a)) 0 = _
  rw [modulePart_pair,hm,Quant.read_add,Quant.read_act,G.zero_mul]

variable {H : Type} [AddCommGroup H]

lemma witness_of_bound {Q : Index G} {L B : ℕ} (hl : L ≤ B) (hd : dim G ≤ L)
    (hc : (group h).ChartBound ((2:ℝ)^L)) {r : H → Vec d} {v : H → ℝ} {T : H → Coeff G}
    (hp : (group h).Polynomial (fun x => pair h (r x) (T x)))
    (hb : ∀ x, ‖pair h (r x) (T x)‖ ≤ (2:ℝ)^L)
    (ht : ∀ x i, grade G i = G.step → T x i = term Q (v x) i)
    (hg : ∀ {c : Vertex k → Vec (dim G)}, (group h).CubeMod c →
      (∀ u, ‖c u‖ ≤ (2:ℝ)^L) → ∃ a, (group h).Cube a ∧
        (∀ u, (group h).EquivMod (a u) (c u)) ∧
        (∀ u, ‖(raw h).encode ((group h).mul ((group h).inv (a u)) (c u))‖ ≤ (2:ℝ)^B) ∧
        (∀ u, ‖(raw h).encode ((group h).mul ((group h).inv (c u)) (a u))‖ ≤ (2:ℝ)^B)) :
    ∃ Z, Witness G Q D k B r v Z := by
  let b (x : H) := pair h (r x) (T x)
  let Z := fun x => readout h (b x)
  have hz : NP D L Z :=
    ⟨dim G,hd,group h,rfl,hc,b,hp,hb,readout h,readout_form h,fun _ => rfl⟩
  refine ⟨Z,hz.mono hl,fun x t => ?_⟩
  let c (u : Vertex k) := b (affine x t u)
  obtain ⟨a,ha,he,hu,hv⟩ := hg (c:=c) (hp k x t) (fun u => hb _)
  let z (u : Vertex k) := (group h).mul ((group h).inv (a u)) (c u)
  obtain ⟨hc',hb'⟩ := encode_cube (h:=h) ha
  refine ⟨fun u => (proj h).toFun (a u),fun u => modulePart h (a u),
    fun u => (proj h).toFun (z u),fun u => modulePart h (z u),hc',hb',fun u => ?_⟩
  have hi : integral (z u) := he u
  have hi' : integral ((raw h).encode (z u)) := (raw h).encode_integral hi
  have hil : ‖G.inv ((proj h).toFun (z u))‖ ≤ (2:ℝ)^B := by
    rw [← (proj h).inv,show (group h).inv (z u) = (group h).mul ((group h).inv (c u)) (a u)
      by simp only [z,Model.inv_prod,Model.inv_inv]]
    exact (base_norm G D _).trans (hv u)
  have hm : (group h).mul (a u) (z u) = pair h (r (affine x t u)) (T (affine x t u)) :=
    (group h).mul_inv_cancel _ _
  obtain ⟨hr,hv',hw⟩ := point_identity h _ _ _ _ hm
  exact ⟨(proj h).lattice _ hi,(base_norm G D _).trans (hu u),hil,coeff_whole G D hi',
    fun i => (coeff_bound G D _ i).trans (hu u),hr,fun i h' =>
      (hv' i h').trans (ht _ _ h'),hw⟩

#print axioms point_identity
#print axioms witness_of_bound
end Cyclic.Orders.Agreement.Trans
end
