import OrdersMomentsFinish
import OrdersMomentsDirect

/-! One common-list reduction. All period and moment conclusions use
the same exceptional set, including across output columns. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row)
open Sharp (eps)
variable {k e d L M R : ℕ} {H I : Type} [AddCommGroup H] [Fintype I]

def Output [Fintype H] (e k L : ℕ) (g : H → ℝ) (η : ℝ) :=
  ∃ d, ∃ (F v : Fin d → H → ℝ) (w : Fin d → Params k H → Word k → ℤ),
    TopData k e L F v w ∧ ∃ J, Dict (e-1) L J ∧
      pr (fun c : Params k H => ¬((∀ j, Star e (w j c) (v j) c) ∧
        N (e-1) L J (points c) (alt (fun t => g (slot t c)) - topValue F w c))) ≤ η

lemma Output.mono [Fintype H] {g : H → ℝ} {η ε : ℝ} (h : Output e k L g η)
    (hL : L ≤ M) (hη : η ≤ ε) : Output e k M g ε := by
  obtain ⟨d,F,v,w,hF,J,hJ,hg⟩ := h
  exact ⟨d,F,v,w,hF.mono hL,J,hJ.mono hL,(pr_mono fun _ he hx =>
    he ⟨hx.1,hx.2.mono hL⟩).trans (hg.trans hη)⟩

lemma topSize_le (e k L : ℕ) : L ≤ topSize e k L ∧ projectBits e k e L ≤ topSize e k L :=
  by unfold topSize; omega

lemma weightSize_le (e k : ℕ) (hi : Fintype.card I ≤ L) :
    vertexBits k e e (Fintype.card I) (projectBits e k e L) ≤ topSize e k L := by
  unfold topSize vertexBits symBits
  omega

lemma top_data {v : H → Fin d → ℝ} {w : Params k H → Word k → Row d} {F : Fin d → H → ℝ}
    (hd : d ≤ L) (hf : ∀ j, NP e L (F j))
    (hw : ∀ c t j, |w c t j| ≤ (2:ℤ)^M)
    (hv : ∀ j, IntegralLift (k-e) M (fun x => v x j)) (b : ℝ)
    {l : ℕ} (hm : M ≤ l) (hl : L ≤ l) :
    TopData k e l (fun j x => b * F j x) (fun j x => v x j) (fun j c t => w c t j) :=
  ⟨hd.trans hl,fun j => ⟨((hf j).scale b).mono hl,(hv j).mono hm,
    fun c t => (hw c t j).trans (pow_le_pow_right₀ (by norm_num) hm)⟩⟩

variable [Fintype H]

set_option maxHeartbeats 600000 in
theorem reduction {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {F : Fin d → H → ℝ} {V : Params k H → Prop} {g : H → ℝ} {η : ℝ}
    (hd : d ≤ L) (hi : Fintype.card I ≤ L) (hf : ∀ j, NP e L (F j))
    (ha : ∀ c, Bounded p (a c) e L)
    (he : ∀ c, V c → alt (fun t => g (slot t c)) = expression p (a c) F (tuple c))
    (hη : eps L ≤ η) (hs : η ≤ Moments.radius k) (hv : pr (fun c => ¬V c) ≤ η)
    {D : Finset (H → ℝ)} (hD : Dict (e-1) M D) (hp : Prepared e (e+k+1) M F D)
    (hweak : ∀ {r : ℕ} {z : Fin r → Row d}, r ≤ d →
      (∀ i, Frequent e k L (Three I) F (z i)) →
      ∃ K, Dict (e-1) R K ∧ ∀ i, Local (e-1) e R K (pairFn (z i) F)) :
    Output e k (totalSize e k R M L) g (η + loss k * (4*η)) := by
  let G := Moments.retain V (label ha) η
  let W := Weak e p a G
  have hη₀ : 0 ≤ η := (eps_pos _).le.trans hη
  have hG := Moments.retain_prob (label ha) hη₀ hv
  obtain ⟨P⟩ := projection (S := W) e (weak_bound hi ha)
  obtain ⟨K,hK,hk⟩ := hweak (z := fun i => (P.basis i).1) P.rank_le
    (fun i => frequent_rows hd hi ha he hη _ (P.basis i).2)
  let a' := fun c => P.L ∘ a c
  have hh (c) := projection_bounds P hd (ha c)
  have ht (i : Fin k) : pr (fun z : Params k H × H => ¬Test e p a' i z.1 z.2) ≤ 4*η :=
    (pr_mono fun _ hx hz => hx (projected_test P i _ _ hz)).trans (hG i)
  obtain ⟨w,v,hw,hv',hg⟩ := vertex_recovery (by positivity)
    (Moments.tolerance hη₀ hs).1 (fun c => (hh c).1) ht
  let b := topSize e k L
  have hl : L ≤ b := (topSize_le _ _ _).1
  have hproj : projectBits e k e L ≤ b := (topSize_le _ _ _).2
  have htop : b ≤ totalSize e k R M L := by unfold totalSize b;omega
  have hbudget := weightSize_le e k hi
  have ht' := top_data hd hf hw hv' (P.D:ℝ)⁻¹ hbudget hl
  refine ⟨_,_,_,_,ht'.mono htop,
    _, (scaled_dict (dict_union hK hD) (denominator e P.D)).mono
      (show R+M ≤ totalSize e k R M L by unfold totalSize;omega),?_⟩
  refine Moments.combine hv hg ?_
  intro c hc hgood
  obtain ⟨hseries,hstar⟩ := not_not.mp hgood
  apply not_not.mpr
  refine ⟨hstar,?_⟩
  rw [he c (not_not.mp hc)]
  have hb (t q j) := (hw t q j).trans (pow_le_pow_right₀ (by norm_num) hbudget)
  have hz (j i) := ((hh c).2 j i).trans (pow_le_pow_right₀ (by norm_num) hproj)
  have h₁ := finish_single P hp hk ((hh c).1.weaken le_rfl hproj) hz
    (w := w) hb (hi.trans hl) (hd.trans hl) c hseries
  exact h₁.mono (Nat.le_add_left _ _)

end Reduce
#print axioms Reduce.reduction
end Cyclic.Orders.Agreement
end
