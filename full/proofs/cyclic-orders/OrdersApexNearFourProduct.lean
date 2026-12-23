import OrdersNearFourBlockDefs
import OrdersApexClock

/-! Multiply a nonempty family of readouts on the same block.
The interleaved orbit contains all component orbits and has the
same least period. Only the variations of the readouts are summed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Block
open Nil (Model Interleaved.model Interleaved.dim Interleaved.pack Interleaved.read)
open Gowers Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {ι : Type} {D n p r : ℕ} [NeZero p]

private lemma prod_diff (S : Finset ι) (f g : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S, f i) - (∏ i ∈ S, g i)‖ ≤ ∑ i ∈ S, ‖f i - g i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g a * ∏ i ∈ S, f i) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    have hp : ‖∏ i ∈ S, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf i)
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg a)).trans ih)

open Nil.Interleaved

theorem prod_bound [Fintype ι] [Nonempty ι] {d : ι → ℕ} {g : ι → ZMod p → ℂ}
    (hr : Fintype.card ι ≤ 2^r) (hg : ∀ i, Block (d i) n (g i)) (hb : ∀ i, Bdd (g i)) :
    Block (∑ i, d i) (n+r) (fun x => ∏ i, g i x) := by
  intro N _ t q
  choose c hc G hstep hreal a ha hleast hcost using fun i => hg i t q
  let J := model G
  let u := pack G a
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hr' (i : ι) : (G i).Rationality 1 := ((G i).rationality_iff _).mpr (hreal i).lie_height
  have hp' (i : ι) : (G i).PresentationHeight 1 :=
    ((G i).presentation_iff _).mpr (by simpa using (hreal i).group_height)
  obtain ⟨h₁,h₂⟩ := unit_heights G hr' hp'
  have hpow (i : ι) (l : ℕ) : read G (J.pow u l) i = (G i).pow (a i) l := by
    refine ((projection G i).pow u l).trans ?_
    exact congrArg (fun z => (G i).pow z l) (read_pack G a i)
  refine ⟨dim c,by rw [dim_eq];exact sum_le_sum (fun i _ => hc i),
    J,step_const G hstep,J.realized h₁ h₂,u,?_,?_,?_⟩
  · apply (integral_iff G _).mpr
    intro i
    rw [hpow]
    exact ha i
  · intro l hl hN hz
    apply hleast j l hl hN
    rw [← hpow]
    exact (integral_iff G _).mp hz j
  intro x y
  let ρ := J.dist (J.orbit u x) (J.orbit u y)
  have hρ : 0 ≤ ρ := J.dist_nonneg _ _
  have hproj (i : ι) : (G i).dist ((G i).orbit (a i) x) ((G i).orbit (a i) y) ≤ ρ := by
    have hh := (projection_lip G i).dist_le_mul (J.project (J.orbit u x)) (J.project (J.orbit u y))
    rw [NNReal.coe_one,one_mul] at hh
    unfold Model.orbit
    rw [← hpow,← hpow]
    exact hh
  have hB (i : ι) := mul_le_mul_of_nonneg_left (hproj i) (by positivity : 0 ≤ (2:ℝ)^n)
  constructor
  · exact ((hcost j x y).1.trans (hB j)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hρ)
  let f := fun i => g i (blockIndex p t q.val x)
  let h := fun i => g i (blockIndex p t q.val y)
  refine (mul_le_mul_of_nonneg_left (prod_diff univ f h (fun i => hb i _) (fun i => hb i _))
    (abs_nonneg _)).trans ?_
  rw [mul_sum]
  have hh (i : ι) : |cutoff (x-t)| * ‖f i - h i‖ ≤ 2^n * ρ :=
    (hcost i x y).2.trans (hB i)
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add,mul_comm ((2:ℝ)^n) (2^r),mul_assoc ((2:ℝ)^r)]
  exact mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤ 2^r by exact_mod_cast hr)
    (show 0 ≤ 2^n * ρ by positivity)

theorem prod [Fintype ι] [Nonempty ι] {g : ι → ZMod p → ℂ}
    (hg : ∀ i, Block D n (g i)) (hb : ∀ i, Bdd (g i)) :
    Block (Fintype.card ι * D) (n + Fintype.card ι) (fun x => ∏ i, g i x) := by
  intro N _ t q
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (prod_bound (d := fun _ => D) Nat.lt_two_pow_self.le hg hb t q)

theorem prod_finset (S : Finset ι) (hS : S.Nonempty) {g : ι → ZMod p → ℂ}
    (hg : ∀ i ∈ S, Block D n (g i)) (hb : ∀ i ∈ S, Bdd (g i)) :
    Block (S.card * D) (n + S.card) (fun x => ∏ i ∈ S, g i x) := by
  have : Nonempty S := hS.to_subtype
  intro N _ t q
  have h := prod (g := fun i : S => g i) (fun i => hg _ i.property) (fun i => hb _ i.property) t q
  have he (x : ZMod p) : (∏ i : S, g i x) = ∏ i ∈ S, g i x :=
    prod_attach S (fun i => g i x)
  simpa only [Fintype.card_coe,he] using h

theorem mul {g h : ZMod p → ℂ} (hg : Block D n g) (hh : Block D n h)
    (h1 : Bdd g) (h2 : Bdd h) :
    Block (D+D) (n+1) (fun x => g x * h x) := by
  let f := fun i : Bool => if i then g else h
  have hf (i : Bool) : Block D n (f i) := by cases i; exact hh; exact hg
  have hb (i : Bool) : Bdd (f i) := by cases i; exact h2; exact h1
  intro N _ t q
  simpa only [Fintype.sum_bool,Fintype.prod_bool,f,if_true,if_false,Bool.false_eq_true] using
    (prod_bound (d := fun _ => D) (r := 1) (by simp) hf hb t q)

#print axioms prod_bound
#print axioms prod
#print axioms prod_finset
#print axioms mul
end Cyclic.Orders.NearFour.Block
end
