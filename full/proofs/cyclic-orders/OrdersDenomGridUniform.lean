import OrdersDenomGridRational

/-! Uniform denominators on arbitrary families of separately additive tests.
Choose just one tuple per denominator; this costs at most Q observations,
independently of the size of any of the individual test domains. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.DenomGrid
open Finset Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {Q : ℕ} {ζ : ℝ} {ι V X : Type} [AddCommMonoid V]

theorem select_values (d : X → ℕ) (hp : ∀ x, 0 < d x) (hb : ∀ x, d x ≤ Q) :
    ∃ s : Finset ℕ, s.card ≤ Q ∧ ∃ u : ↥s → X, ∀ x, ∃ j, d x = d (u j) := by
  let s := (Icc 1 Q).filter fun n => ∃ x, d x = n
  have hs : s.card ≤ Q := by
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hex : ∀ n : ↥s, ∃ x, d x = n.val :=
    fun n => (mem_filter.mp n.property).2
  refine ⟨s,hs,fun j => (hex j).choose,fun x => ?_⟩
  let j : ↥s := ⟨d x,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp x,hb x⟩,⟨x,rfl⟩⟩⟩
  exact ⟨j,(hex j).choose_spec.symm⟩

def cross (v : X → ι → V) (b : ι → Finset X) : ι → V :=
  fun i => ∑ x ∈ b i, v x i

theorem cross_single (v : X → ι → V) (x : X) :
    cross v (fun _ => {x}) = v x := by
  funext i
  simp [cross]

theorem cross_update (v : X → ι → V) (b : ι → Finset X) (i : ι) (s : Finset X) :
    cross v (update b i s) = update (cross v b) i (∑ x ∈ s, v x i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [cross]
  · simp [cross,hj]

def Separate (F : (ι → V) → ℝ) : Prop :=
  ∀ (u : ι → V) (i : ι) (a b : V),
    F (update u i (a+b)) = F (update u i a) + F (update u i b)

theorem cross_diff (F : (ι → V) → ℝ) (hF : Separate F)
    (v : X → ι → V) (b : ι → Finset X) (i : ι) (x : X) :
    F (cross v (update b i {x})) = F (cross v b) - F (cross v (toggle i x b)) ∨
    F (cross v (update b i {x})) = F (cross v (toggle i x b)) - F (cross v b) := by
  rw [cross_update,sum_singleton,toggle,cross_update]
  by_cases hx : x ∈ b i
  · left
    rw [if_pos hx,eq_sub_iff_add_eq,← hF,add_sum_erase (b i) (fun k => v k i) hx]
    exact congrArg F (update_eq_self _ _)
  · right
    rw [if_neg hx,sum_insert hx,hF]
    change _ = _ + F (update (cross v b) i (cross v b i)) - _
    rw [update_eq_self,add_sub_cancel_right]

theorem cross_dvd (F : (ι → V) → ℝ) (hF : Separate F)
    (v : X → ι → V) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (h : ∀ b, Near Q ζ (F (cross v b))) (b : ι → Finset X) (i : ι) (x : X) :
    (rat Q ζ (F (cross v (update b i {x})))).den ∣
      (rat Q ζ (F (cross v b))).den * (rat Q ζ (F (cross v (toggle i x b)))).den := by
  rcases cross_diff F hF v b i x with he | he
  · rw [rat_sub hζ (h _) (h _) (h _) he]
    exact Rat.sub_den_dvd _ _
  · rw [rat_sub hζ (h _) (h _) (h _) he,mul_comm]
    exact Rat.sub_den_dvd _ _

variable [Fintype ι]

theorem cross_lcm [Fintype X] (F : (ι → V) → ℝ) (hF : Separate F)
    (v : X → ι → V) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (h : ∀ b, Near Q ζ (F (cross v b))) :
    univ.lcm (fun x => (rat Q ζ (F (v x))).den) ≤ Q ^ (2 ^ Fintype.card ι) := by
  simpa only [cross_single] using
    (bits_lcm (fun b => (rat Q ζ (F (cross v b))).den)
      (fun _ => Rat.den_ne_zero _) (fun b => (h b).spec.1) (cross_dvd F hF v hζ h))

/-- A fixed cost per slot works for every final error in the separation
regime, regardless of how different the slot radii are. -/
theorem uniform (F : (ι → V) → ℝ) (hF : Separate F)
    (P A : ι → V → Prop) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hinc : ∀ i v, A i v → P i v)
    (hsum : ∀ (i : ι) {Y : Type} (u : Y → V) (s : Finset Y), s.card ≤ Q →
      (∀ j, A i (u j)) → P i (∑ j ∈ s, u j))
    (h : ∀ y, (∀ i, P i (y i)) → Near Q ζ (F y)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ (2 ^ Fintype.card ι) ∧
      ∀ y, (∀ i, A i (y i)) → ∃ a : ℤ, |(q:ℝ) * F y - a| ≤ q * ζ := by
  let D := {y : ι → V // ∀ i, A i (y i)}
  let d : D → ℕ := fun y => (rat Q ζ (F y.val)).den
  have hd : ∀ y : D, Near Q ζ (F y.val) :=
    fun y => h y.val (fun i => hinc _ _ (y.property i))
  obtain ⟨s,hs,u,hu⟩ := select_values d (fun _ => Rat.den_pos _) (fun y => (hd y).spec.1)
  let v : ↥s → ι → V := fun a => (u a).val
  have ht : ∀ b, Near Q ζ (F (cross v b)) := by
    intro b
    apply h
    intro i
    apply hsum i (fun j => v j i) (b i) _ (fun j => (u j).property i)
    exact (card_le_univ _).trans ((Fintype.card_coe s).le.trans hs)
  let f : ↥s → ℕ := fun j => d (u j)
  refine ⟨univ.lcm f,Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _),
    cross_lcm F hF v hζ ht,?_⟩
  intro y hy
  let z : D := ⟨y,hy⟩
  obtain ⟨j,hj⟩ := hu z
  apply (hd z).scale
  change d z ∣ univ.lcm f
  rw [hj]
  exact dvd_lcm (mem_univ j)

#print axioms uniform
end Cyclic.Orders.NearFour.Exact.DenomGrid
end
