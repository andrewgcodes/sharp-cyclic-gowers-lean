import OrdersFibrePhase
import OrdersFibreLift

/-! Padded graph extraction on a fixed ambient power of the cyclic group,
followed by restriction to a full affine slice at no loss of density. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]


def front (h : d ≤ r) : X p r →+ X p d where
  toFun x i := x (Fin.castLE h i)
  map_zero' := rfl
  map_add' _ _ := rfl

def extend (_h : d ≤ r) : X p d →+ X p r where
  toFun x i := if hi : i.val < d then x ⟨i.val,hi⟩ else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; split <;> simp

omit [NeZero p] in
@[simp] theorem front_extend (h : d ≤ r) (a : X p d) : front h (extend h a) = a := by
  ext i
  change (if hi : i.val < d then a ⟨i.val,hi⟩ else 0) = a i
  exact dif_pos i.isLt

theorem padded_cubes (h : d ≤ r) (k : ℕ) (A : X p d → Prop) (ξ : X p d → ZMod p) :
    Cube.pr (exactCube (d := k) (A ∘ front h) (ξ ∘ front h)) =
      Cube.pr (exactCube (d := k) A ξ) := by
  let π := fun x : Params k (X p r) => ((fun i => front h (x.1 i)), front h x.2)
  have hs : Function.Surjective π := by
    rintro ⟨s,b⟩
    exact ⟨(fun i => extend h (s i),extend h b), by simp [π]⟩
  have hu := Chord.map_unif π (fun _ _ => rfl) hs
  rw [← Chord.pullback hu (exactCube A ξ)]
  apply Cube.pr_congr
  intro x
  have he (w : Word k) : slot w (π x) = front h (slot w x) := by
    simp [π, slot,vertex,map_sum]
  simp only [exactCube, inside, Function.comp_apply, he]

theorem freeze (h : d ≤ r) (B : X p r → Prop) :
    ∃ t : X p r, front h t = 0 ∧ Cube.pr B ≤ Cube.pr (fun a => B (extend h a + t)) := by
  let P := fun (b : X p r) (a : X p d) => B (extend h a + (b - extend h (front h b)))
  have he : (𝔼 b, Cube.pr (P b)) = Cube.pr B := by
    have hh (b : X p r) : Cube.pr (P b) = Cube.pr (fun a => B (extend h a + b)) := by
      rw [← Cube.pr_shift_sub (fun a => B (extend h a + b)) (front h b)]
      apply Cube.pr_congr
      intro a
      unfold P
      rw [map_sub]
      exact iff_of_eq (congrArg B (by abel))
    simp only [hh,pr_expect]
    rw [expect_comm]
    have hg (a : X p d) :
        (𝔼 b, if B (extend h a + b) then (1:ℝ) else 0) = 𝔼 b, if B b then (1:ℝ) else 0 :=
      Fintype.expect_equiv (Equiv.addLeft (extend h a)) _ _ (fun _ => rfl)
    simp only [hg,Fintype.expect_const]
  obtain ⟨b,_,hb⟩ := exists_le_of_le_expect univ_nonempty he.ge
  exact ⟨b - extend h (front h b),by simp,hb⟩

def liftFloor (k : ℕ) (η : ℝ) := deltaGraph k η / (2 * 3^(2^k))

def Lifted (ξ : H → ZMod p) (q : H → ℝ) : Prop :=
  (∀ a, q a ∈ Set.Icc (-1 : ℝ) 2) ∧
  (∀ a, ∃ n : ℤ, (p:ℝ) * q a = (n:ℝ)) ∧
  (∀ a y, e (q a * (y : ZMod p).val) = chi (ξ a) y)

omit [AddCommGroup H] [Fintype H] in
theorem lifted (ξ : H → ZMod p) (v : H → ZMod 3) : Lifted ξ (liftFreq ξ v) := by
  refine ⟨fun a => ?_,liftFreq_int ξ v,liftFreq_e ξ v⟩
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hv : (↑(ξ a).val : ℝ)/p < 1 :=
    (div_lt_one hp).mpr (by exact_mod_cast (ξ a).val_lt)
  have hn : 0 ≤ (↑(ξ a).val : ℝ)/p := by positivity
  have hh : (-1 : ℝ) ≤ offset (v a) ∧ (offset (v a) : ℝ) ≤ 1 := by
    exact_mod_cast offset_bounds (v a)
  rw [Set.mem_Icc, liftFreq]
  constructor <;> linarith

theorem padded_graph (hd : d ≤ r) {f : ZMod p → ℝ} (hf : unit f)
    {A : X p d → Prop} {ξ : X p d → ZMod p} {η : ℝ} (hη : 0 ≤ η)
    (ha : η/4 ≤ Cube.pr A) (hm : ∀ a, A a → η^2/16 ≤ freqMass f a (ξ a))
    (hp : (Nat.choose (2^(r+1)) 2 : ℝ) / (p:ℝ)^r ≤ deltaGraph (r+1) η / 2) :
    ∃ q : X p r → ℝ, Lifted (ξ ∘ front hd) q ∧
      liftFloor (r+1) η ≤ Cube.pr (exactCube (d := r+1) (A ∘ front hd) q) := by
  have hc := graph_mod (Nat.lt_succ_of_le hd) hf hη ha hm
  obtain ⟨v,hv⟩ := exists_lift (r+1) (A ∘ front hd) (ξ ∘ front hd)
  rw [padded_cubes, show size (X p r) = (p:ℝ)^r from args_size _ _] at hv
  refine ⟨_,lifted _ v,le_trans ?_ hv⟩
  rw [liftFloor,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

#print axioms padded_graph
#print axioms freeze
end Cyclic.Orders.Fibre
end
