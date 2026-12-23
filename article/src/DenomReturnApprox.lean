import DenomReturnDirections

/-! Agreement with a translated model and a moderate tag on a popular
subset of the prescribed domain, all before taking a section. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable [NeZero p]

theorem strip_model {g' : H p j → ℝ} (h : Strip.Model m g') :
    ∃ N t : J p j → ℝ, Expansion m N ∧ Few m t ∧
      pr (fun z => g' (ρ p j z) ≠ N z + t z) ≤ 1/100 := by
  obtain ⟨d,hd,e,he,X,Y,α,Q,L,t,hX,hY,hQ,hδ,ht,hg⟩ := h
  refine ⟨_,t,⟨d,hd,e,he,X,Y,α,0,Q,L,hX,hY,hQ,hδ,?_⟩,ht,hg⟩
  intro z
  simp

def modelCost (l m : ℕ) := linBits (gapCost l)+7*m
def tagCost (l m : ℕ) := 2000000*gapCost l+7*m

theorem assemble (l m : ℕ) (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : 2^(gapCost l ^ 50) < p)
    (A : J p j → Prop) (g g' N t : J p j → ℝ)
    (ha : 1/2^l ≤ pr A) (hN : Expansion m N) (hT : Few m t)
    (h' : pr (fun z => g' z ≠ N z + t z) ≤ 1/100)
    (hf : Frame (5*l) (delta g)) (hg : Frame l (fun z => g z-g' z)) :
    ∃ (B : J p j → Prop) (M q : J p j → ℝ), Expansion (modelCost l m) M ∧
      Few (tagCost l m) q ∧ 1/2^(firstLoss l) ≤ pr B ∧
      ∀ x, B x → A x ∧ g x = M x + q x := by
  let good := fun z => g' z = N z+t z
  obtain ⟨u,w,hdef,hW⟩ := freeze_gap A good ha h' hf hg
  have hsize : 2 ≤ gapCost l := by unfold gapCost; omega
  obtain ⟨d,hd,Z,L,T,hZ,hTT,hw⟩ :=
    lift_data hsize hp ht (Strip.annihilate (p^2) j) hdef
  let M := fun z => L (Z z)
  let U := fun z => rest (fun i => N (vertex i (z,u)))
  let V := fun z => rest (fun i => t (vertex i (z,u)))
  have hM : Expansion (linBits (gapCost l)) M :=
    (Expansion.linear Z L (fun x i => (hZ i).1 x) (fun x y i => (hZ i).2 x y)).mono
      (Nat.add_le_add_right hd _)
  have hU : Expansion (7*m) U := rest_expansion
    (f := fun i x => N (vertex i (x,u))) (fun i => hN.translate (shift i u))
  have hV : Few (7*m) V := rest_few (f := fun i x => t (vertex i (x,u)))
    (fun i => hT.pull (fun x => vertex i (x,u)))
  refine ⟨_,_,_,hM.add hU,hTT.add hV,hW,?_⟩
  rintro x ⟨⟨hx,ho⟩,he⟩
  refine ⟨hx,?_⟩
  have hrest : rest (fun i => g' (vertex i (x,u))) = U x + V x :=
    (rest_congr (w' := fun i => N (vertex i (x,u))+t (vertex i (x,u)))
      (fun i hi => ho i hi)).trans (rest_add _ _)
  have hh : M x + T x = g x - (U x + V x) := by
    rw [← hrest]
    exact (hw x).symm.trans he
  linarith only [hh]

theorem approximate (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : 2^(gapCost l ^ 50) < p)
    {A : H p j → Prop} {f : H p j → ℝ} (h : Strip.Description l m A f) :
    ∃ (B : J p j → Prop) (M q : J p j → ℝ), Expansion (modelCost l m) M ∧
      Few (tagCost l m) q ∧ 1/2^(firstLoss l) ≤ pr B ∧
      (∀ x, B x → A (ρ p j x) ∧ f (ρ p j x) = M x + q x) ∧
      ∃ g, Frame (5*l) (delta g) ∧ ∀ x, B x → g x = M x + q x := by
  obtain ⟨g,g',F,D,W,ha,hF,hD,herr,hparts,hW,hg,hmodel⟩ := h
  have hF' : Family l F := by
    refine ⟨hF,fun v hv => le_trans (len_mono ?_) hD⟩
    exact fun _ h => herr (mem_biUnion.mpr ⟨v,hv,h⟩)
  let A₀ := fun x => A (ρ p j x) ∧ g (ρ p j x) = f (ρ p j x)
  have hA : 1/2^l ≤ pr A₀ := by
    rw [show pr A₀ = pr (fun x => A x ∧ g x = f x) from pr_ρ (fun x => A x ∧ g x = f x),
      popular]
    exact ha
  have hframe := palette hF' hD hparts (ρ p j)
  have hG : Frame l (fun x => g x-g' x) := by
    refine ⟨F,hF',fun x => ⟨W x,hW x,?_⟩⟩
    simp only [hg,sub_sub_cancel]
  obtain ⟨N,t,hN,hT,h'⟩ := strip_model hmodel
  obtain ⟨B,M,q,hM,hq,hB,hb⟩ := assemble l m hl hp ht A₀ (fun x => g (ρ p j x))
    (fun x => g' (ρ p j x)) N t hA hN hT h' hframe (hG.pull (ρ p j) (map_add _))
  refine ⟨B,M,q,hM,hq,hB,?_,_,hframe,fun x hx => (hb x hx).2⟩
  intro x hx
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hb x hx
  exact ⟨h₁,h₂.symm.trans h₃⟩

#print axioms assemble
#print axioms approximate
end Cyclic.Denom.Return
end
