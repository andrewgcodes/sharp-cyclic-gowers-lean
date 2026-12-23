import OrdersNetworkPairModel
import OrdersCoordLinear
import OrdersCoordLogGroup

/-! The rational maps on the two Lie factors are the linear slot
projections. In particular the diagonal and the vertical first copy
have explicit, lattice-independent logarithmic coordinates. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)
open Sharp.Vertical (extendQ extendQ_apply realQ_unit unit_expansion)

def leftQ : VecQ (dim G) →ₗ[ℚ] VecQ d := LinearMap.funLeft ℚ ℚ (fun i => key G (.inl i))

def rightQ : VecQ (dim G) →ₗ[ℚ] VecQ d where
  toFun := sndVec G
  map_add' u v := by
    funext i
    by_cases h : 2 ≤ G.w i <;> simp [sndVec,diffVec,fstVec,h]; ring
  map_smul' q u := by
    funext i
    by_cases h : 2 ≤ G.w i <;> simp [sndVec,diffVec,fstVec,h,mul_add]

def joinQ : VecQ d × VecQ d →ₗ[ℚ] VecQ (dim G) where
  toFun z := rawPack G z.1 z.2
  map_add' u v := by
    funext j
    revert j
    apply keys
    · intro i; simp
    intro i; simp; ring
  map_smul' q u := by
    funext j
    revert j
    apply keys
    · intro i; simp
    intro i; simp [mul_sub]

def diagQ : VecQ d →ₗ[ℚ] VecQ (dim G) :=
  (joinQ G).comp (LinearMap.id.prod LinearMap.id)

def clip {R : Type} [Zero R] (x : Fin d → R) (i : Fin d) : R :=
  if G.w i < 2 then 0 else x i

def clipQ : VecQ d →ₗ[ℚ] VecQ d where
  toFun := clip G
  map_add' u v := by funext i; by_cases h : G.w i < 2 <;> simp [clip,h]
  map_smul' q u := by funext i; by_cases h : G.w i < 2 <;> simp [clip,h]

def sideQ : VecQ d →ₗ[ℚ] VecQ (dim G) :=
  (joinQ G).comp ((clipQ G).prod 0)

lemma extend_leftQ (z : Vec (dim G)) : extendQ (leftQ G) z = fstVec G z := by
  let L : Vec (dim G) →ₗ[ℝ] Vec d := LinearMap.funLeft ℝ ℝ (fun i => key G (.inl i))
  have he : extendQ (leftQ G) = L := by
    apply Sharp.Vertical.of_rational_eq
    intro x
    rw [extendQ_apply]
    rfl
  exact LinearMap.congr_fun he z

lemma extend_rightQ (z : Vec (dim G)) : extendQ (rightQ G) z = sndVec G z := by
  let L : Vec (dim G) →ₗ[ℝ] Vec d := {
    toFun := sndVec G
    map_add' u v := by
      funext i
      by_cases h : 2 ≤ G.w i <;> simp [sndVec,diffVec,fstVec,h]; ring
    map_smul' q u := by
      funext i
      by_cases h : 2 ≤ G.w i <;> simp [sndVec,diffVec,fstVec,h,mul_add] }
  have he : extendQ (rightQ G) = L := by
    apply Sharp.Vertical.of_rational_eq
    intro x
    rw [extendQ_apply]
    change realQ (sndVec G x) = sndVec G (realQ x)
    funext i
    by_cases h : 2 ≤ G.w i <;> simp [Sharp.Vertical.realQ,sndVec,diffVec,fstVec,h]
  exact LinearMap.congr_fun he z

lemma projection_log {π : (H G).Hom G} {L : VecQ (dim G) →ₗ[ℚ] VecQ d}
    (hπ : Continuous π.toFun)
    (h : ∀ i, G.log (π.toFun (axis i 1)) = extendQ L (axis i 1)) (x : Vec (dim G)) :
    G.log (π.toFun x) = extendQ L ((H G).log x) := by
  obtain ⟨A,hA⟩ := π.linearize hπ
  have he (i : Fin (dim G)) : A (axis i 1) = extendQ L (axis i 1) := by
    simpa only [hA,Model.log_axis] using h i
  rw [hA,← unit_expansion ((H G).log x)]
  simp only [map_sum,map_smul,he]

theorem left_log (x : Vec (dim G)) :
    G.log ((left G).toFun x) = extendQ (leftQ G) ((H G).log x) := by
  apply projection_log G (left_continuous G)
  apply keys
  · intro i
    simp only [left,Raw.encode_axis,extend_leftQ,fst_axis₁,Model.log_axis]
  intro i
  simp only [left,Raw.encode_axis,extend_leftQ,fst_axis₂,Model.log_zero]

theorem right_log (x : Vec (dim G)) :
    G.log ((right G).toFun x) = extendQ (rightQ G) ((H G).log x) := by
  apply projection_log G (right_continuous G)
  apply keys
  · intro i
    simp only [right,Raw.encode_axis,extend_rightQ,snd_axis₁,Model.log_axis]
  intro i
  simp only [right,Raw.encode_axis,extend_rightQ,snd_axis₂,Model.log_axis]

theorem pack_log {x y : Vec d} (h : G.Agree 2 x y) :
    (H G).log (pack G x y) = rawPack G (G.log x) (G.log y) := by
  have hx := left_log G (pack G x y)
  have hy := right_log G (pack G x y)
  rw [pack_left,extend_leftQ] at hx
  rw [pack_right G h,extend_rightQ] at hy
  rw [hx,hy,repack]

lemma ext_raw {A : VecQ d →ₗ[ℚ] VecQ (dim G)}
    {r : Vec d → Vec (dim G)}
    (h : ∀ x, realQ (A x) = r (realQ x))
    (h₁ : ∀ x y, r (x+y) = r x + r y)
    (h₂ : ∀ (t : ℝ) x, r (t • x) = t • r x) (x : Vec d) :
    extendQ A x = r x := by
  let B : Vec d →ₗ[ℝ] Vec (dim G) := ⟨⟨r,h₁⟩,h₂⟩
  have he : extendQ A = B := by
    apply Sharp.Vertical.of_rational_eq
    intro q
    rw [extendQ_apply]
    exact h q
  exact LinearMap.congr_fun he _

lemma extend_diagQ (x : Vec d) : extendQ (diagQ G) x = rawPack G x x := by
  apply ext_raw G (r := fun z => rawPack G z z)
  · intro q
    change realQ (rawPack G q q) = _
    funext j
    revert j
    apply keys <;> intro i <;> simp [Sharp.Vertical.realQ]
  · intro u v
    funext j
    revert j
    apply keys <;> intro i <;> simp
  intro t u
  funext j
  revert j
  apply keys <;> intro i <;> simp

lemma extend_sideQ (x : Vec d) : extendQ (sideQ G) x = rawPack G (clip G x) 0 := by
  apply ext_raw G (r := fun z => rawPack G (clip G z) 0)
  · intro q
    change realQ (rawPack G (clip G q) 0) = _
    funext j
    revert j
    apply keys <;> intro i <;> simp [Sharp.Vertical.realQ,clip] <;> split <;> simp
  · intro u v
    funext j
    revert j
    apply keys
    · intro i;by_cases hi : G.w i < 2 <;> simp [clip,hi]
    intro i
    simp [clip,not_lt.mpr i.property,add_comm]
  intro t u
  funext j
  revert j
  apply keys
  · intro i;by_cases hi : G.w i < 2 <;> simp [clip,hi]
  intro i
  simp [clip,not_lt.mpr i.property]

theorem diag_log (x : Vec d) :
    (H G).log ((diag G).toFun x) = extendQ (diagQ G) (G.log x) := by
  rw [extend_diagQ]
  exact pack_log G (fun _ _ => rfl)

theorem side_log {x : Vec d} (hx : G.level 2 x) :
    (H G).log (pack G x 0) = extendQ (sideQ G) (G.log x) := by
  have he : clip G (G.log x) = G.log x := by
    funext i
    by_cases hi : G.w i < 2
    · exact (if_pos hi).trans (((G.log_level x 2).mpr hx) i hi).symm
    exact if_neg hi
  rw [pack_log G (y := 0) hx,G.log_zero,extend_sideQ,he]

theorem diag_exp (x : Vec d) :
    (H G).exp (extendQ (diagQ G) x) = (diag G).toFun (G.exp x) := by
  apply (H G).log_injective
  rw [Model.log_exp,diag_log,Model.log_exp]

theorem side_exp {x : Vec d} (hx : G.level 2 x) :
    (H G).exp (extendQ (sideQ G) x) = pack G (G.exp x) 0 := by
  apply (H G).log_injective
  rw [Model.log_exp,side_log G ((G.exp_level _ _).mpr hx),Model.log_exp]

#print axioms diag_exp
#print axioms side_exp
#print axioms left_log
#print axioms right_log
#print axioms pack_log
end Cyclic.Orders.Nil.Pair
end
