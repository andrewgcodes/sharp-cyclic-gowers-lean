import OrdersNetworkPairRaw

/-! Projections, diagonal and top filtration of the paired model. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

lemma raw_level (n : ℕ) (x : Vec (dim G)) :
    (raw G).level n x ↔ G.level n (fstVec G x) ∧ G.Agree (n+1) (fstVec G x) (sndVec G x) := by
  constructor
  · intro h
    constructor
    · intro i hi
      exact h (key G (.inl i)) (by change weight G _ < _; rw [weight_key,wt];exact hi)
    intro i hi
    by_cases he : 2 ≤ G.w i
    · let j : Up G := ⟨i,he⟩
      have hj : weight G (key G (.inr j)) < n := by rw [weight_key,wt];dsimp [j];omega
      change _ = sndVec G x j.val
      rw [second_up,h _ hj,add_zero]
    exact (second_low G _ _ (by omega)).symm
  rintro ⟨h,h'⟩
  intro j
  revert j
  apply keys
  · intro i hi
    change weight G _ < _ at hi
    rw [weight_key,wt] at hi
    exact h i hi
  intro i hi
  change weight G _ < _ at hi
  rw [weight_key,wt] at hi
  have he := h' i.val (by omega)
  rw [second_up] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

def left : (H G).Hom G where
  toFun x := fstVec G ((raw G).encode x)
  mul x y := by
    change fstVec G ((raw G).encode ((raw G).model.mul x y)) = _
    rw [Raw.encode_mul]
    exact fst_op G _ _
  level n x h := ((raw_level G _ _).mp ((raw G).encode_level h)).1
  lattice _ h := integral_first G ((raw G).encode_integral h)

def right : (H G).Hom G where
  toFun x := sndVec G ((raw G).encode x)
  mul x y := by
    change sndVec G ((raw G).encode ((raw G).model.mul x y)) = _
    rw [Raw.encode_mul]
    exact snd_op G _ _
  level n x h := by
    obtain ⟨hl,he⟩ := (raw_level G _ _).mp ((raw G).encode_level h)
    exact fun i hi => (he i (by omega)).symm.trans (hl i hi)
  lattice _ h := integral_second G ((raw G).encode_integral h)

lemma same (x : Vec (dim G)) : G.Agree 2 ((left G).toFun x) ((right G).toFun x) :=
  agreement G _

lemma joint_injective {x y : Vec (dim G)} (hl : (left G).toFun x = (left G).toFun y)
    (hr : (right G).toFun x = (right G).toFun y) : x = y :=
  (raw G).encode_injective (both_injective G hl hr)

@[simp] lemma pack_left (x y : Vec d) : (left G).toFun (pack G x y) = x := by
  simp [left,pack]

lemma pack_right {x y : Vec d} (h : G.Agree 2 x y) :
    (right G).toFun (pack G x y) = y := by
  simp only [right,pack,Raw.encode_decode]
  exact second_pack G h

@[simp] lemma pack_eta (x : Vec (dim G)) :
    pack G ((left G).toFun x) ((right G).toFun x) = x :=
  joint_injective G (pack_left G _ _) (pack_right G (same G x))

lemma pack_integral {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (pack G x y) := (raw G).decode_integral (integral_pack G hx hy)

lemma level_iff (n : ℕ) (x : Vec (dim G)) :
    (H G).level n x ↔ G.level n ((left G).toFun x) ∧
      G.Agree (n+1) ((left G).toFun x) ((right G).toFun x) :=
  ((raw G).encode_level_iff n x).symm.trans (raw_level G n _)

def diag : G.Hom (H G) where
  toFun x := pack G x x
  mul x y := by
    apply joint_injective G
    · rw [Model.Hom.mul,pack_left,pack_left,pack_left]
    rw [Model.Hom.mul]
    have he (z : Vec d) : (right G).toFun (pack G z z) = z := pack_right G (fun _ _ => rfl)
    rw [he,he,he]
  level n x hx := by
    rw [level_iff,pack_left,pack_right G (show G.Agree 2 x x from fun _ _ => rfl)]
    exact ⟨hx,fun _ _ => rfl⟩
  lattice x h := pack_integral G h h

@[simp] lemma diag_left (x : Vec d) : (left G).toFun ((diag G).toFun x) = x := pack_left G _ _
@[simp] lemma diag_right (x : Vec d) : (right G).toFun ((diag G).toFun x) = x :=
  pack_right G (fun _ _ => rfl)

theorem top_iff (z : Vec (dim G)) : (H G).level G.step z ↔
    ∃ x, G.level G.step x ∧ z = (diag G).toFun x := by
  refine ⟨fun hz => ?_,?_⟩
  · obtain ⟨hx,he⟩ := (level_iff G _ _).mp hz
    refine ⟨_,hx,joint_injective G (diag_left G _).symm ?_⟩
    rw [diag_right]
    exact funext fun i => (he i (Nat.lt_succ_of_le (G.degree i))).symm
  rintro ⟨x,hx,rfl⟩
  exact (diag G).level _ _ hx

lemma left_continuous : Continuous (left G).toFun :=
  continuous_pi fun i => (continuous_apply (key G (.inl i))).comp (raw G).encode_continuous

lemma right_continuous : Continuous (right G).toFun := by
  apply continuous_pi
  intro i
  by_cases hi : 2 ≤ G.w i
  · let j : Up G := ⟨i,hi⟩
    change Continuous (fun x => sndVec G ((raw G).encode x) j.val)
    simp only [second_up]
    exact ((continuous_apply _).comp (left_continuous G)).add
      ((continuous_apply _).comp (raw G).encode_continuous)
  change Continuous (fun x => sndVec G ((raw G).encode x) i)
  simp only [second_low G _ i (lt_of_not_ge hi)]
  exact (continuous_apply (key G (.inl i))).comp (raw G).encode_continuous

lemma pack_continuous : Continuous (Function.uncurry (pack G)) := by
  apply (raw G).decode_continuous.comp
    (f := fun z : Vec d × Vec d => rawPack G z.1 z.2)
  apply continuous_pi
  apply keys
  · intro i
    simp only [pack_base]
    exact (continuous_apply _).comp continuous_fst
  intro i
  simp only [pack_diff]
  exact ((continuous_apply _).comp continuous_snd).sub ((continuous_apply _).comp continuous_fst)

lemma diag_continuous : Continuous (diag G).toFun :=
  (pack_continuous G).comp (continuous_id.prodMk continuous_id)

#print axioms left
#print axioms right
#print axioms diag
#print axioms top_iff
end Cyclic.Orders.Nil.Pair
end
