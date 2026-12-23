import OrdersDescentNPBasic
import OrdersPartnersQuantProduct

/-! A list of nil-polynomials has one simultaneous realization on an
interleaved product. The total bit budget can be the sum of the original
budgets. The readouts retain their separate weights. -/
noncomputable section
namespace Cyclic.Orders.Agreement.NP
open Nil Nil.Interleaved Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {H ι : Type} [AddCommGroup H] [Fintype ι]
  {k j e L M : ℕ} {f g : H → ℝ}

lemma read_form {d : ι → ℕ} (G : ∀ i, Model (d i)) (i : ι)
    {F : Vec (d i) → ℝ} (hF : Bin.Form (G i) e F) :
    Bin.Form (model G) e (fun x => F (read G x i)) := by
  induction hF with
  | const c => exact .const c
  | add _ _ ih ig => exact ih.add ig
  | var j _ ih =>
    have he : (model G).w (key G i j) = (G i).w j := weight_key G i j
    simpa only [he] using! ih.var (key G i j)
  | mono h _ ih => exact ih.mono h

theorem joint_vary {e L : ι → ℕ} {f : ι → H → ℝ}
    (hf : ∀ i, NP (e i) (L i) (f i)) (hk : ∀ i, e i ≤ k) :
    ∃ d ≤ ∑ i, L i, ∃ G : Model d, G.step = k ∧ G.ChartBound ((2:ℝ)^(∑ i, L i)) ∧
      ∃ g : H → Vec d, G.Polynomial g ∧ (∀ x, ‖g x‖ ≤ (2:ℝ)^(∑ i, L i)) ∧
        ∀ i, ∃ F : Vec d → ℝ, Bin.Form G (e i) F ∧ ∀ x, f i x = F (g x) := by
  unfold NP at hf
  choose d hd G hs hc g hp hb F hF hval using hf
  have hdim : dim d ≤ ∑ i, L i := by rw [dim_eq]; exact sum_le_sum fun i _ => hd i
  have hle (i) : (2:ℝ)^(L i) ≤ 2^(∑ j, L j) :=
    pow_le_pow_right₀ (by norm_num) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hstep : (model G).step ≤ k :=
    Finset.sup_le fun i _ => (hs i).le.trans (hk i)
  let h := fun i => ((model G).degree i).trans hstep
  let u := fun x => pack G (fun i => g i x)
  have hu : (model G).Polynomial u := polynomial G g hp
  have hchart := chart_bound G (M := (2:ℝ)^(∑ i, L i)) (one_le_pow₀ (by norm_num))
    (fun i => (hc i).mono (hle i))
  refine ⟨dim d,hdim,(model G).withStep k h,rfl,withStep_chart hchart hstep,
    u,((model G).toStep k h).polynomial hu,?_,?_⟩
  · intro x
    refine norm_le_of_read G (by positivity) (fun i => ?_)
    simp only [u,read_pack]
    exact (hb i x).trans (hle i)
  · intro i
    refine ⟨_,withStep_form (read_form G i (hF i)) h,fun x => ?_⟩
    simpa only [u,read_pack] using! hval i x

theorem joint {f : ι → H → ℝ} (hf : ∀ i, NP e L (f i)) :
    ∃ d ≤ Fintype.card ι * L, ∃ G : Model d, G.step = e ∧
      G.ChartBound ((2:ℝ)^(Fintype.card ι * L)) ∧ ∃ g : H → Vec d, G.Polynomial g ∧
      (∀ x, ‖g x‖ ≤ (2:ℝ)^(Fintype.card ι * L)) ∧
        ∀ i, ∃ F : Vec d → ℝ, Bin.Form G e F ∧ ∀ x, f i x = F (g x) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using
    joint_vary (e := fun _ => e) (L := fun _ => L) (f := f) hf (k := e) (fun _ => le_rfl)

theorem pair (hf : NP e L f) (hg : NP j M g) (he : e ≤ k) (hj : j ≤ k) :
    ∃ d ≤ L+M, ∃ G : Model d, G.step = k ∧ G.ChartBound ((2:ℝ)^(L+M)) ∧
      ∃ u : H → Vec d, G.Polynomial u ∧ (∀ x, ‖u x‖ ≤ (2:ℝ)^(L+M)) ∧
        ∃ F P : Vec d → ℝ, Bin.Form G e F ∧ Bin.Form G j P ∧
          (∀ x, f x = F (u x)) ∧ ∀ x, g x = P (u x) := by
  let t := fun b : Bool => if b then e else j
  let b := fun a : Bool => if a then L else M
  let q := fun a : Bool => if a then f else g
  have hq (i) : NP (t i) (b i) (q i) := by cases i; exact hg; exact hf
  have hk (i) : t i ≤ k := by cases i; exact hj; exact he
  obtain ⟨d,hd,G,hs,hc,u,hu,hb,hr⟩ := joint_vary hq hk
  obtain ⟨F,hF,hf'⟩ := hr true
  obtain ⟨P,hP,hg'⟩ := hr false
  have hsum : (∑ i, b i) = L+M := Fintype.sum_bool b
  rw [hsum] at hd hc hb
  exact ⟨d,hd,G,hs,hc,u,hu,hb,F,P,hF,hP,hf',hg'⟩

#print axioms joint_vary
#print axioms joint
#print axioms pair
end Cyclic.Orders.Agreement.NP
end
