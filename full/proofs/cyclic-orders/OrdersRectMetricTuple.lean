import OrdersRectMetricBounds
import OrdersOrderedMetricBasic
import OrdersCoefficientsTable

/-! Short tuples on a single chain. All entries are treated together,
including when the span of the free input is zero. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric.Tuple
open Denom.Exact Coefficients Ordered Short Finset
open scoped Classical
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H]
  {k d n L t r K : ℕ} {C : Balls V} {P : Fin d → V}

def width (L : ℕ) := (L+1)*L+L

def pack (k : ℕ) (P : Fin d → V) : Fin (k*d) → Fin k → V :=
  flatten (fun i j => Pi.single i (P j))

omit [Module ℚ V] in
lemma packed {f : Fin k → V} (hk : k ≤ L) (h : ∀ i, Thick C t (RBox L P) (f i)) :
    Thick (pointBalls (Fin k) C) t (RBox (width L) (pack k P)) f := by
  unfold Thick at h
  choose g hg he using h
  exact ⟨g,(RBox.vec P g hg).mono ((Nat.mul_le_mul_left _ hk).trans
    (Nat.le_add_right _ _)),fun i => he i⟩

omit [Module ℚ V] in
lemma packed_chain {F : H → Row r H V} (hn : 2 ≤ n) (hk : k ≤ L) (u : Fin k → H)
    (h : PrefixOK r n (fun _ => True) (fun v : H → V => ∀ x, Thick C t (RBox L P) (v x))
      (fun z x => F x z)) :
    chain (combined (pointBalls (Fin k) C) t (width L) (pack k P)) r n
      (fun z i => F (u i) z) := by
  exact liftOK h le_rfl (fun f i => f (u i)) (fun _ _ => rfl) (fun _ _ => trivial)
    (fun f hf => Balls.mono _ (by omega : 1 ≤ n)
      (to_combined (packed (f := fun i => f (u i)) hk (fun i => hf _))))

omit [Module ℚ V] [AddCommGroup V] [AddCommGroup H] in
lemma symbol_count [Fintype H] {A : Finset V} (ha : A.card ≤ 2^L) (hk : k ≤ L)
    (F : Row r H (Fin k → V)) (hf : ∀ z i, F z i ∈ A) :
    symbols (fun _ => True) F ≤ 2^(width L) := by
  let : DecidableEq (Fin k → V) := fun a b => Classical.propDecidable (a = b)
  let f : (Fin k → A) → (Fin k → V) := fun x i => (x i).val
  have hs : univ.image F ⊆ univ.image f := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨fun i => ⟨F z i,hf z i⟩,mem_univ _,rfl⟩
  simp only [symbols,filter_true]
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  refine (Nat.pow_le_pow_left ha k).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul (Nat.le_succ L) hk).trans
    (Nat.le_add_right _ _))

lemma stable (C : Balls V) (hC : Lift.Stable C) : Lift.Stable (pointBalls (Fin k) C) :=
  fun r _ _ h i => hC r (h i)

omit [Module ℚ V] [AddCommGroup H] in
lemma from_entry {A : Finset V} (hP : ∀ i, P i ∈ A) (F : Row r H (Fin k → V))
    (hF : ∀ z i, F z i ∈ A) {v : Fin k → V}
    (h : source (fun _ => True) F (pack k P) v) (i : Fin k) : Uses 1 A (v i) := by
  rcases h with ⟨z,_,rfl⟩|⟨j,rfl⟩
  · exact Uses.of_mem le_rfl (hF _ _)
  · simp only [pack,flatten,Pi.single_apply]
    split
    · exact Uses.of_mem le_rfl (hP _)
    · exact Uses.zero _ _

omit [Module ℚ V] in
lemma unpack_one {U : Fin d → Fin k → V} {f : Fin k → V}
    (h : Thick (pointBalls (Fin k) C) t (RBox L U) f) (i : Fin k) :
    Thick C t (RBox L (flatten U)) (f i) := by
  obtain ⟨g,⟨D,z,hD,hd,hz,he⟩,hg⟩ := h
  have hp : RBox L (fun j => U j i) (g i) := by
    refine ⟨D,z,hD,hd,hz,?_⟩
    simpa only [ev,Pi.smul_apply,Finset.sum_apply] using congrFun he i
  let e : Fin d ↪ Fin (d*k) :=
    ⟨fun j => finProdFinEquiv (j,i),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  have hu (j : Fin d) : flatten U (e j) = U j i := by
    change flatten U (finProdFinEquiv (j,i)) = _
    simp only [flatten,Equiv.symm_apply_apply]
  exact ⟨g i,Short.box_embed e hu hp,hg i⟩

omit [Module ℚ V] [AddCommGroup H] in
lemma err_of_tuple {G : Row r H (H → V)} (hg : D r n G) :
    E 0 r n (fun _ x z => G z x) := by
  refine E_zero.mpr ⟨fun _ => 0,fun _ => ⟨0,by positivity⟩,?_⟩
  simpa only [Pi.zero_apply,sub_zero] using hg

#print axioms packed_chain
#print axioms unpack_one
end Cyclic.Orders.Rect.Metric.Tuple
end
