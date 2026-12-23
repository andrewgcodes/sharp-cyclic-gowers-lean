import OrdersShortAgreementPatterns

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
open Cube
variable {F D : Finset (H → ℝ)} {T : Finset (X →+ H)} {S : Finset H}

lemma affine_form {g : X → H} (hg : Span (basis T S) e g) :
    ∃ c : H, ∃ φ : X →+ H, ∀ x, g x = c + φ x := by
  induction hg with
  | zero => exact ⟨0,0,by simp⟩
  | atom ha =>
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨c,_,rfl⟩ := mem_image.mp ha
      exact ⟨c,0,by simp⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact ⟨0,t,by simp⟩
  | add _ _ ih ig =>
    obtain ⟨c,f,hf⟩ := ih
    obtain ⟨b,g,hg⟩ := ig
    exact ⟨c+b,f+g,fun x => by simp only [Pi.add_apply,hf,hg,AddMonoidHom.add_apply]; abel⟩
  | neg _ ih =>
    obtain ⟨c,f,hf⟩ := ih
    exact ⟨-c,-f,fun x => by simp [hf,add_comm]⟩
  | mono _ _ ih => exact ih

lemma apply_slot {g : X → H} (hg : Span (basis T S) e g) (q : Params k X) (w : Word k) :
    Span (inputs T S q) (2^(e+(1+k))) (g (slot w q)) := by
  have he (u) (hu : u ∈ basis T S) :
      Span (inputs T S q) (1+k*1) (atX H (slot w q) u) := by
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
      exact (Span.atom (mem_union_left _ (mem_union_left _ hc))).mono (by omega)
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hu
    change Span _ _ (φ (slot w q))
    simp only [slot,Gowers.vertex,map_add,map_sum]
    apply Span.add
    · exact .atom (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hφ)))
    have h (i : Fin k) : φ (q.1 i) ∈ inputs T S q :=
      mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hφ⟩)
    exact (Span.sum (s := w) fun i _ => Span.atom (h i)).mono
      (Nat.mul_le_mul_right _ (by simpa using card_le_univ w))
  apply (hg.transfer he).mono
  rw [pow_add,mul_one]
  exact Nat.mul_le_mul (le_two _) (le_two _)

lemma Chain.pattern (hs : Chain e L F D) (ht : Tower L e D)
    {V : X → ℝ} (hv : Span (family (e+1) F T S) (2^L) V)
    (q : Params (e+2) X) :
    N e (L+(L+cost e L (e+1+(1+(e+2))))) D (inputs T S q) (delta V q.1 q.2) := by
  unfold N
  rw [pow_add]
  apply hv.transfer (φ := diffHom q.1 q.2)
  intro u hu
  obtain ⟨⟨f,g⟩,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨hf,hg⟩ := mem_product.mp hp
  have h := mem_forms.mp hg
  obtain ⟨c,φ,hφ⟩ := affine_form h
  let p : Params (e+2) H := (fun i => φ (q.1 i),c+φ q.2)
  change ∀ x, g x = c + φ x at hφ
  have he (w) : g (slot w q) = slot w p := by
    simp only [hφ,slot,Gowers.vertex,p,map_add,map_sum,add_assoc]
  have h₀ : diffHom q.1 q.2 (fun x => f (g x)) = delta f p.1 p.2 := by
    change alt (fun w => f (g (slot w q))) = _
    simp only [he];rfl
  change Span _ _ (diffHom q.1 q.2 (fun x => f (g x)))
  rw [h₀]
  exact hs.reduce (ht.value _ _) hf p (fun w => (he w) ▸ apply_slot h q w)

def Valid (e k L P B : ℕ) : Prop :=
  ∀ {p a : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {H : Type} [AddCommGroup H] {F : Finset (H → ℝ)}, F.card ≤ L → Tower L e F →
    ∀ {X : Type} [Fintype X] [AddCommGroup X], (∀ x : X, p^a • x = 0) →
    ∀ (T : Finset (X →+ H)) (S : Finset H), T.card ≤ L → S.card ≤ L → ∀ U : X → ℝ,
      (∀ q : Params k X, N e L F (inputs T S q) (delta U q.1 q.2)) →
      eps L ≤ pr (fun x => N e L F (S ∪ args T x) (U x)) →
      ∀ x, N e B F (S ∪ args T x) (U x)

def Remove (e L P B : ℕ) : Prop :=
  ∀ {p a : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {H : Type} [AddCommGroup H] {F : Finset (H → ℝ)}, F.card ≤ L → Tower L e F →
    ∀ {X : Type} [Fintype X] [AddCommGroup X], (∀ x : X, p^a • x = 0) →
    ∀ (T : Finset (X →+ H)) (S : Finset H), T.card ≤ L → S.card ≤ L → ∀ z : ℝ,
      eps L ≤ pr (fun x => N e L F (S ∪ args T x) z) → N e B F S z

def All (e k : ℕ) := ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, Valid e k L P (L^C)
def Drop (e : ℕ) := ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, Remove e L P (L^C)

lemma remove_zero : Drop 0 := by
  refine ⟨1,le_rfl,fun L _ => ⟨0,?_⟩⟩
  intro p a inst hp H hH F hF ht X hX hX' hX₀ T S hT hS z hz
  obtain ⟨x,hx⟩ := pr_exists ((eps_pos L).trans_le hz)
  rw [pow_one]
  refine Span.enlarge hx ?_
  intro u hu
  obtain ⟨f,hf,y,hy,rfl⟩ := mem_generators.mp hu
  have h := mem_forms.mpr hy
  simp [forms] at h
  subst y
  exact mem_generators.mpr ⟨f,hf,0,.zero,rfl⟩

lemma bins_rate (e : ℕ) : Rate (bins e) :=
  Rate.self.add ((Rate.self.add (.const 2)).mul (Rate.self.mul
    (((Rate.const 1).add ((Rate.const 2).mul (Rate.self.add Rate.self))).pow e)))

theorem remove_succ (hi : All e (e+2)) : Drop (e+1) := by
  obtain ⟨c,hc,hi⟩ := hi
  let M := fun n => n+(n+cost e n (e+1+(1+(e+2))))+bins (e+1) n
  have hr : Rate M := (Rate.self.add (Rate.self.add
    (cost_rate e Rate.self (Rate.const _)))).add (bins_rate _)
  obtain ⟨C,hC,hb⟩ := ((hr.pow c).add (.const 1))
  refine ⟨C,hC,?_⟩
  intro L hL
  have hl : L ≤ M L := by unfold M; omega
  have hl' := hl.trans (le_pow hc)
  obtain ⟨P,hP⟩ := hi (M L) (hL.trans hl)
  refine ⟨P,?_⟩
  intro p a inst hp H hH F hF ht X hX hX' hX₀ T S hT hS z hz
  obtain ⟨V,hv,he⟩ := freeze hT hS hF hz
  cases ht with
  | @next _ _ D hd hs hstep =>
    let g := V - fun _ => z
    have hh (q : Params (e+2) X) : N e (M L) D (inputs T S q) (delta g q.1 q.2) := by
      rw [show g = _ from rfl,delta_sub,delta_const,sub_zero]
      exact (hstep.pattern hd hv q).mono (by unfold M;omega)
    have he' : eps (M L) ≤ pr (fun x => N e (M L) D (S ∪ args T x) (g x)) := by
      refine (eps_le (by unfold M;omega : bins (e+1) L ≤ M L)).trans (he.trans (pr_mono ?_))
      intro x hx
      change N _ _ _ _ (V x - z)
      rw [hx,sub_self]
      exact N.zero
    have hx := hP hp ((card_le_card hs).trans (hF.trans hl)) (hd.mono hl) hX₀
      T S (hT.trans hl) (hS.trans hl) g hh he' 0
    have hremove : N e ((M L)^c) D S (V 0 - z) := by
      refine Span.enlarge hx ?_
      intro u hu
      obtain ⟨f,hf,t,ht,rfl⟩ := mem_generators.mp hu
      refine mem_generators.mpr ⟨f,hf,t,?_,rfl⟩
      apply (ht.bind (m := 1) ?_).mono (by simp)
      intro a ha
      rcases mem_union.mp ha with h|h
      · exact .atom h
      obtain ⟨φ,_,rfl⟩ := mem_image.mp h
      rw [map_zero];exact .nil
    have hzero := (eval_zero hv).mono hl'
    have ht' := hzero.sub (hremove.weaken (Nat.le_succ _) le_rfl hs (Subset.refl _))
    rw [sub_sub_cancel] at ht'
    exact ht'.mono (hb L hL)

end Propagate

end Cyclic.Orders.Agreement
end
