import OrdersApexEmbedProduct
import OrdersControlTransferChar
import OrdersDenomHaarMap

/-! Appending one circle forces the least return time to be the
specified order. The projection to the original quotient has
Lipschitz constant one, including when the original model is trivial. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Interleaved Transfer
set_option autoImplicit false
variable {s d e N : ℕ} {G : Model d} {K : Model e}

theorem Model.Hom.nonexpanding (π : G.Hom K) (hπ : ∀ x, ‖π.toFun x‖ ≤ ‖x‖) :
    LipschitzWith 1 π.induced := by
  have cost {x y : Vec d} {r : ℝ} (hc : G.Chain (fun _ => True) x y r) :
      K.dist (π.toFun x) (π.toFun y) ≤ r := by
    induction hc with
    | refl => exact (K.dist_self _).le
    | @step y r _ b _ ih =>
      rw [π.mul]
      exact (K.dist_triangle _ _ _).trans (add_le_add ih ((K.dist_step _ _).trans (hπ b)))
    | @back y r _ b _ ih =>
      rw [π.mul,π.inv]
      refine (K.dist_triangle _ _ _).trans (add_le_add ih ?_)
      rw [K.dist_symm]
      have h := K.dist_step (π.toFun b) (K.mul (K.inv (π.toFun b)) (π.toFun y))
      rw [K.mul_inv_cancel] at h
      exact h.trans (hπ b)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  obtain ⟨a,rfl⟩ := G.project_surjective x
  obtain ⟨b,rfl⟩ := G.project_surjective y
  rw [π.induced_project,π.induced_project,K.dist_project,G.dist_project,NNReal.coe_one,one_mul]
  refine le_csInf (G.costs_nonempty a b) ?_
  rintro r ⟨z,hz,he⟩
  rw [← K.dist_congr (.refl _) (π.equiv he)]
  exact cost hz

lemma Interleaved.projection_lip {ι : Type} [Fintype ι] {c : ι → ℕ}
    (J : ∀ i, Model (c i)) (i : ι) : LipschitzWith 1 (projection J i).induced := by
  apply Model.Hom.nonexpanding
  exact fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    norm_le_pi_norm x (key J i j)

namespace Clock
def tick (N : ℕ) : Vec 1 := fun _ => 1/(N:ℝ)

lemma tick_pow (hs : 2 ≤ s) (N m : ℕ) (j : Fin 1) :
    (circle s hs).pow (tick N) m j = (m:ℝ) / N := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (circle s hs).pow (tick N) m j + 1/(N:ℝ) = _
    rw [ih,Nat.cast_succ,add_div]


lemma tick_linear [NeZero N] (hs : 2 ≤ s) : (circle s hs).Linear N (tick N) := by
  intro j
  exact ⟨1,by rw [tick_pow,div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)),Int.cast_one]⟩

lemma tick_exact (hs : 2 ≤ s) (m : ℕ) (hm : 0 < m) (hlt : m < N) :
    ¬(circle s hs).Linear m (tick N) := by
  intro h
  obtain ⟨z,hz⟩ := h 0
  rw [tick_pow] at hz
  have hn : 0 < N := hm.trans hlt
  have hpos : 0 < (z:ℝ) := by rw [← hz]; positivity
  have hone : (z:ℝ) < 1 := by
    rw [← hz,div_lt_one (by positivity : 0 < (N:ℝ))]
    exact_mod_cast hlt
  have h₀ : 0 < z := by exact_mod_cast hpos
  have h₁ : z < 1 := by exact_mod_cast hone
  omega

def dims (d : ℕ) : Bool → ℕ
  | false => d
  | true => 1

def factors (G : Model d) (hs : 2 ≤ s) : (i : Bool) → Model (dims d i)
  | false => G
  | true => circle s hs

def point (N : ℕ) (x : Vec d) : (i : Bool) → Vec (dims d i)
  | false => x
  | true => tick N
end Clock

theorem Model.add_clock [NeZero N] (hs : 2 ≤ s) (hk : G.step = s-1) (hr : G.Realized)
    {a : G.Point} (ha : a^N ∈ G.lattice) :
    ∃ e : ℕ, e = d+1 ∧ ∃ K : Model e, K.step = s-1 ∧ K.Realized ∧
      ∃ b : K.Point, b^N ∈ K.lattice ∧ (∀ i : ℕ, 0 < i → i < N → b^i ∉ K.lattice) ∧
        ∃ π : K.Space → G.Space, LipschitzWith 1 π ∧ ∀ m : ℕ,
          π (QuotientGroup.mk (b^m)) = QuotientGroup.mk (a^m) := by
  obtain ⟨x,rfl⟩ := G.ofVec.surjective a
  let J := Clock.factors G hs
  let K := model J
  let z := pack J (Clock.point N x)
  have hdim : dim (Clock.dims d) = d+1 := by
    rw [Interleaved.dim_eq,Fintype.sum_bool]
    exact Nat.add_comm _ _
  have hstep : K.step = s-1 := step_const J (by rintro (_|_);exact hk; rfl)
  have hreal : K.Realized := by
    have hr' : G.Rationality 1 := (G.rationality_iff 1).mpr hr.lie_height
    have hp' : G.PresentationHeight 1 := (G.presentation_iff 1).mpr (by simpa using hr.group_height)
    obtain ⟨h₁,h₂⟩ := unit_heights J
      (by rintro (_|_); exact hr'; exact (circle_heights hs).1)
      (by rintro (_|_); exact hp'; exact (circle_heights hs).2)
    exact K.realized h₁ h₂
  have hread (m : ℕ) (i : Bool) :
      read J (K.pow z m) i = (J i).pow (Clock.point N x i) m := by
    refine ((projection J i).pow z m).trans ?_
    exact congrArg (fun t => (J i).pow t m) (read_pack J (Clock.point N x) i)
  refine ⟨_,hdim,K,hstep,hreal,K.ofVec z,?_,?_,(projection J false).induced,projection_lip J false,?_⟩
  · apply (K.linear_iff z).mp
    apply (integral_iff J _).mpr
    intro i
    rw [hread]
    cases i
    · exact (G.linear_iff x).mpr ha
    · exact Clock.tick_linear hs
  · intro i hi hn he
    have ht := (integral_iff J _).mp ((K.linear_iff z).mpr he) true
    rw [hread] at ht
    exact Clock.tick_exact hs i hi hn ht
  intro m
  rw [← K.ofVec_pow,← G.ofVec_pow]
  exact congrArg G.project (hread m false)

#print axioms Model.Hom.nonexpanding
#print axioms Model.add_clock
end Cyclic.Orders.Nil
end
