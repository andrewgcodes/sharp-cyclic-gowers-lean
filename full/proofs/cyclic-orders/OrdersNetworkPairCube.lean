import OrdersNetworkPairGlue

/-! The real kernel of horizontal displacement in an (a+1)-cube is
the a-cube group of the paired model, with the same lattice. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)
open Model
open Sampling (cubeModel encode decode)
variable (k : ℕ)

lemma encode_continuous : Continuous (encode G k) := by
  apply continuous_pi
  intro i
  exact (Sampling.coeff _).continuous_of_finiteDimensional.comp
    (continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _))

lemma decode_continuous : Continuous (decode G k) := by
  apply continuous_pi
  intro w
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const

lemma encode_level {n : ℕ} {x : Vertex k → Vec d} (h : ∀ w, G.level n (x w)) :
    (cubeModel G k).level n (encode G k x) := by
  intro j
  revert j
  apply Sampling.all_keys
  intro i s hi
  rw [Sampling.cubeModel_w] at hi
  rw [Sampling.encode_key]
  simp only [fun w => h w i hi]
  exact map_zero _

abbrev Parent := cubeModel G (k+1)
abbrev Child := cubeModel (H G) k

def insertPair (x : Vec (Sampling.dim (H G) k)) :=
  encode G (k+1) (flatten G (decode (H G) k x))

lemma insert_decode (x : Vec (Sampling.dim (H G) k)) :
    decode G (k+1) (insertPair G k x) = flatten G (decode (H G) k x) :=
  Sampling.decode_encode G _ (cube_flat G (Sampling.decode_cube _ _ _))

def embedding : (Child G k).Hom (Parent G k) where
  toFun := insertPair G k
  mul x y := by
    apply Sampling.decode_injective G (k+1)
    funext w
    rw [insert_decode]
    change _ = decode G (k+1) (Sampling.join G (k+1) _ _) w
    rw [Sampling.decode_join,insert_decode,insert_decode]
    obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
    · rw [flat_lower,flat_lower,flat_lower,← Model.Hom.mul]
      exact congrArg (left G).toFun (Sampling.decode_join (H G) k x y v)
    rw [flat_upper,flat_upper,flat_upper,← Model.Hom.mul]
    exact congrArg (right G).toFun (Sampling.decode_join (H G) k x y v)
  level n x hx := by
    apply encode_level
    intro w
    obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
    · rw [flat_lower]
      exact (left G).level _ _ ((Sampling.ev (H G) k v).level _ _ hx)
    rw [flat_upper]
    exact (right G).level _ _ ((Sampling.ev (H G) k v).level _ _ hx)
  lattice x hx := by
    apply Sampling.encode_integral
    intro w
    obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
    · rw [flat_lower]
      exact (left G).lattice _ (Sampling.decode_integral _ _ hx _)
    rw [flat_upper]
    exact (right G).lattice _ (Sampling.decode_integral _ _ hx _)

lemma embedding_continuous : Continuous (embedding G k).toFun := by
  apply (encode_continuous G (k+1)).comp (f := fun x => flatten G (decode (H G) k x))
  apply continuous_pi
  intro w
  obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
  · simp only [flat_lower]
    exact (left_continuous G).comp ((continuous_apply v).comp (decode_continuous (H G) k))
  simp only [flat_upper]
  exact (right_continuous G).comp ((continuous_apply v).comp (decode_continuous (H G) k))

lemma embedding_inj : Function.Injective (embedding G k).onSpace := by
  apply Model.Hom.onSpace_injective
  intro x y hx
  change (cubeModel G (k+1)).EquivMod (insertPair G k x) (insertPair G k y) at hx
  rw [Sampling.equiv_iff,insert_decode,insert_decode] at hx
  apply (Sampling.equiv_iff _ _ _ _).mpr
  intro w
  have hl := hx (lower 0 w)
  have hr := hx (upper 0 w)
  rw [flat_lower,flat_lower] at hl
  rw [flat_upper,flat_upper] at hr
  exact (equiv_iff G _ _).mpr ⟨hl,hr⟩

def displacement (x : Vec (Sampling.dim G (k+1))) :=
  horizontal G (decode G (k+1) x (upper 0 ∅)) -
    horizontal G (decode G (k+1) x (lower 0 ∅))

lemma displacement_mul (x y : Vec (Sampling.dim G (k+1))) :
    displacement G k ((Parent G k).mul x y) = displacement G k x + displacement G k y := by
  change displacement G k (Sampling.join G (k+1) x y) = _
  simp only [displacement,Sampling.decode_join,horizontal_mul]
  abel

theorem displacement_ker (x : Vec (Sampling.dim G (k+1))) :
    displacement G k x = 0 ↔ ∃ y, (embedding G k).toFun y = x := by
  constructor
  · intro hx
    let c := decode G (k+1) x
    have hc : G.Cube c := Sampling.decode_cube _ _ _
    refine ⟨encode (H G) k (separate G c),?_⟩
    apply Sampling.decode_injective G (k+1)
    change decode _ _ (insertPair _ _ _) = c
    rw [insert_decode,Sampling.decode_encode _ _ (separate_cube G hc),flat_separate G hc hx]
  rintro ⟨y,rfl⟩
  change displacement G k (insertPair G k y) = 0
  rw [displacement,insert_decode,flat_lower,flat_upper,sub_eq_zero]
  exact ((horizontal_agree G).mpr (same G _)).symm

#print axioms embedding
#print axioms embedding_inj
#print axioms displacement_ker
end Cyclic.Orders.Nil.Pair
end
