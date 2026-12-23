import OrdersCoefficientsBoxes
import Network

/-! In a three-list network record one low-cost discrepancy for each
selected row. Passing to their span charges each such row only once. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Net
open Finset Network
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H]
variable {n t d k M N D L : ℕ} {P : Fin k → V} {S T : Submodule ℚ V} {x y : V}

def Rep (S : Submodule ℚ V) (M : ℕ) (P : Fin k → V) (x : V) :=
  ∃ y, Network.Word M P y ∧ x-y ∈ S

lemma Rep.mono (h : Rep S M P x) (hs : S ≤ T) (hm : M ≤ N) : Rep T N P x := by
  obtain ⟨y,hw,hy⟩ := h
  exact ⟨y,hw.mono hm,hs hy⟩

lemma Rep.scale (h : Rep S M P x) (hd : D ≤ L) : Rep S (L*M) P (D • x) := by
  obtain ⟨y,hw,hy⟩ := h
  refine ⟨D • y,hw.scale hd,?_⟩
  rw [← smul_sub]
  exact S.toAddSubmonoid.nsmul_mem hy _

lemma Rep.combo {r : ℕ} (a : Vec r) (ha : Small L a) (f : Fin r → V)
    (hf : ∀ i, Rep S M P (f i)) (hr : r ≤ n) :
    Rep S (n*(L*M)) P (∑ i, a i • f i) := by
  unfold Rep at hf
  choose g hg he using hf
  refine ⟨_,Network.Word.combo a ha g hg hr,?_⟩
  rw [← sum_sub_distrib]
  exact S.sum_mem fun i _ => by rw [← smul_sub]; exact S.toAddSubgroup.zsmul_mem (he i) _

def Charged (B : Balls V) (t : ℕ) (S : Submodule ℚ V) := ∀ x ∈ S, B.near t x

lemma charged_sum {B : Balls V} {s : ℕ} (h : Charged B t S) (g : Charged B s T) :
    Charged B (t+s) (S ⊔ T) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  exact B.triangle (h u hu) (g v hv)

lemma charged_span (B : Balls V) (hB : Short.Lift.Stable B)
    (f : Fin d → V) (hf : ∀ i, B.near t (f i)) :
    Charged B (d*t) (Submodule.span ℚ (Set.range f)) := by
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,rfl⟩ := hx
  have h := Short.Lift.sum_near B (fun i => c i • f i) (fun i => hB _ (hf i)) univ
  rwa [card_univ,Fintype.card_fin] at h

lemma charged_sup {ι : Type} (B : Balls V) (T : ι → Submodule ℚ V) (s : Finset ι)
    (h : ∀ i, Charged B t (T i)) : Charged B (s.card*t) (s.sup T) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [sup_empty,Submodule.mem_bot] at hx
    rw [hx]
    exact B.zero _
  | @insert i s hi ih =>
    rw [sup_insert,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact charged_sum (h i) ih

def Valid (B : Balls V) (t M : ℕ) (U : H → Fin d → V) (A : Finset V) (R : Rel H d) :=
  ∀ x y u v w, R x y u v w →
    Small M u ∧ Small M v ∧ Small M w ∧ ev (U x) u ∈ A ∧ ev (U y) v ∈ A ∧
      ev (U (x+y)) w ∈ A ∧ B.near t (ev (U x) u + ev (U y) v + ev (U (x+y)) w)

variable {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {B : Balls V}

omit [Module ℚ V] in
lemma batch_near (h : Valid B t M U A R) {z s : H} {c : Vec d} (hc : batch R z s c) :
    Small M c ∧ ev (U z) c ∈ A ∧ ∃ u v y, u ∈ occ R s ∧ Small M v ∧
      (y = z - s ∨ y = s - z) ∧ B.near t (ev (U z) c + (ev (U s) u + ev (U y) v)) := by
  obtain ⟨u,v,hc|hc|hc⟩ := hc
  · obtain ⟨_,hv,hw,_,_,ha,he⟩ := h _ _ _ _ _ hc
    rw [add_sub_cancel] at ha he
    refine ⟨hw,ha,u,v,z-s,⟨z,c,v,Or.inr (Or.inl hc)⟩,hv,Or.inl rfl,?_⟩
    rwa [add_comm]
  · obtain ⟨hw,hv,_,ha,_,_,he⟩ := h _ _ _ _ _ hc
    rw [add_sub_cancel] at he
    refine ⟨hw,ha,u,v,s-z,⟨z,c,v,Or.inl hc⟩,hv,Or.inr rfl,?_⟩
    convert he using 1
    abel
  · obtain ⟨hv,hw,_,_,ha,_,he⟩ := h _ _ _ _ _ hc
    rw [sub_add_cancel] at he
    refine ⟨hw,ha,u,v,s-z,?_,hv,Or.inr rfl,?_⟩
    · refine ⟨s-z,v,c,Or.inl ?_⟩
      rw [sub_sub_cancel]
      exact hc
    · convert he using 1
      abel

omit [Module ℚ V] in
lemma occurs (h : Valid B t M U A R) {z : H} {c : Vec d} (hc : c ∈ occ R z) :
    Small M c ∧ ev (U z) c ∈ A := by
  obtain ⟨_,hb⟩ := hc
  exact ⟨(batch_near h hb).1,(batch_near h hb).2.1⟩

#print axioms charged_span
#print axioms batch_near
end Cyclic.Orders.Coefficients.Net
end
