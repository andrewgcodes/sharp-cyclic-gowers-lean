import OrdersPartnersQuantProduct
import OrdersFibreTest
import OrdersFibreTable
import LinkTest

noncomputable section
namespace Cyclic.Orders.Fibre
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers Gowers.Glue Nil.Interleaved

variable {k p s B : ℕ} {H ι : Type} [AddCommGroup H]

theorem Test.product [Fintype ι] [Nonempty ι] (f : ι → H → ℂ) (h : ∀ i, Test k B (f i)) :
    Test k (B + Fintype.card ι * (B+1)) (fun x => ∏ i, f i x) := by
  unfold Test at h
  choose d hd G hs hG g hg F hF he using h
  let n := Fintype.card ι
  let b := B + n*(B+1)
  have hB : B ≤ b := Nat.le_add_right _ _
  have hn : n ≤ n*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hL : (n:ℝ) * 2^B ≤ 2^b := by
    rw [show b = B + n*(B+1) from rfl,pow_add,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn' : n ≤ 2^(n*(B+1)) := hn.trans (Nat.lt_two_pow_self).le
    exact_mod_cast hn'
  refine ⟨dim d,?_,model G,common_step G hs,
    (chart_bound G (one_le_pow₀ (by norm_num)) hG).mono (two_pow_real hB),_,
    polynomial G g hg,fun z => ∏ i, F i (read G z i),⟨?_,?_⟩,?_⟩
  · rw [dim_eq]
    calc
      _ ≤ ∑ _ : ι, (B+1) := sum_le_sum fun i _ => (hd i).trans (Nat.le_succ _)
      _ = n*(B+1) := by simp [n]
      _ ≤ _ := Nat.le_add_left _ _
  · intro x
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => (hF i).1 _)
  · intro x y
    have hh := (Coord.Test.product_bound univ (fun i => F i (read G x i)) (fun i => F i (read G y i))
      (fun i => (hF i).1 _) (fun i => (hF i).1 _) (2^B * (model G).dist x y)
      (fun i => ((hF i).2 _ _).trans
        (mul_le_mul_of_nonneg_left (distance G x y i) (by positivity)))).2
    rw [card_univ,← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hL ((model G).dist_nonneg _ _))
  · intro x
    simp only [read_pack,he]

theorem products (r : ℕ) (_hr : 1 ≤ r) : Products r := by
  let N := (range (r+1)).sup fun j => copiesDiag (j+1)+1
  refine ⟨1+2*N+1,?_⟩
  intro p d B _ _ _ hdr hB G F hG _ hF _ a b
  let φ : ZMod p →+ X p (d+1) := AddMonoidHom.mk'
    (fun x _ => commonSlope (d+1) * x) (fun x y => funext fun _ => mul_add _ _ _)
  let v : Fin (copiesDiag (d+1)) → X p (d+1) := fun j i => a i + b j
  let f : Option (Fin (copiesDiag (d+1))) → ZMod p → ℂ
    | none => F
    | some j => fun x => ↑(G (v j + φ x))
  have h : ∀ i, Test (r+1) B (f i) := by
    rintro (_|j)
    · exact hF
    · exact Test.restrict hG φ (v j)
  have he (x : ZMod p) (j : Fin (copiesDiag (d+1))) :
      v j + φ x = (fun i => a i + (commonSlope (d+1) * x + b j)) := by
    ext i
    change a i + b j + commonSlope (d+1) * x = _
    rw [add_assoc,add_comm (b j)]
  have hn : copiesDiag (d+1)+1 ≤ N :=
    le_sup (f := fun j => copiesDiag (j+1)+1) (mem_range.mpr (by omega : d < r+1))
  have hb : B + Fintype.card (Option (Fin (copiesDiag (d+1)))) * (B+1) ≤ B^(1+2*N+1) := by
    rw [Fintype.card_option,Fintype.card_fin]
    refine le_trans ?_ (stretch hB (1+2*N))
    calc
      _ ≤ B + N*(2*B) := Nat.add_le_add_left (Nat.mul_le_mul hn (by omega)) _
      _ = _ := by ring
  simpa only [Fintype.prod_option,f,he,diagonalProduct,Complex.ofReal_prod,mul_comm] using
    (Test.product f h).mono hb

theorem Distance.joint [NeZero p] [Fintype ι] [Nonempty ι]
    (ρ : ι → DistFn p s) (h : ∀ i, Distance k B (ρ i)) :
    ∃ σ : DistFn p s, Distance k (Fintype.card ι * B) σ ∧
      ∀ x y i, ρ i x y ≤ σ x y := by
  unfold Distance at h
  choose d hd G hs hG g hg R h₁ h₂ he using h
  have hb : B ≤ Fintype.card ι * B := Nat.le_mul_of_pos_left B Fintype.card_pos
  let u := fun x => pack G (fun i => g i x)
  refine ⟨fun x y => 2^B * (model G).dist (u x) (u y),
    ⟨dim d,?_,model G,common_step G hs,
      (chart_bound G (one_le_pow₀ (by norm_num)) hG).mono (two_pow_real hb),
      u,polynomial G g hg,2^B,one_le_pow₀ (by norm_num),two_pow_real hb,fun _ _ => rfl⟩,?_⟩
  · rw [dim_eq]
    exact (sum_le_sum (s := univ) (fun i _ => hd i)).trans_eq (by simp)
  · intro x y i
    rw [he]
    have hl : (G i).dist (g i x) (g i y) ≤ (model G).dist (u x) (u y) := by
      simpa only [u,read_pack] using distance G (u x) (u y) i
    exact mul_le_mul (h₂ i) hl ((G i).dist_nonneg _ _) (by positivity)

theorem Distance.join [NeZero p] {ρ σ : DistFn p s}
    (hρ : Distance k B ρ) (hσ : Distance k B σ) (hB : 2 ≤ B) :
    ∃ τ : DistFn p s, Distance k (B^2) τ ∧ ∀ x y, ρ x y ≤ τ x y ∧ σ x y ≤ τ x y := by
  let f : Bool → DistFn p s := fun i => if i then ρ else σ
  have h (i) : Distance k B (f i) := by cases i; exact hσ; exact hρ
  obtain ⟨τ,ht,he⟩ := Distance.joint f h
  exact ⟨τ,ht.mono (by rw [Fintype.card_bool,sq]; exact Nat.mul_le_mul_right _ hB),
    fun x y => ⟨he x y true,he x y false⟩⟩

#print axioms products
#print axioms Distance.join

end Cyclic.Orders.Fibre
end
