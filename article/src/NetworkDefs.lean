import CubeHierarchy

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Rel (H : Type) (d : ℕ) := H → H → Vec d → Vec d → Vec d → Prop

def ev (P : Fin d → V) (c : Vec d) := ∑ i, c i • P i
def Small (B : ℕ) (c : Vec d) := ∀ i, (c i).natAbs ≤ B
def Box (M : ℕ) (P : Fin k → V) (v : V) :=
  ∃ (D : ℕ) (c : Vec k), 0 < D ∧ D ≤ M ∧ Small M c ∧ D • v = ev P c

def Valid (B : ℕ) (U : H → Fin d → V) (A : Finset V) (R : Rel H d) :=
  ∀ x y u v w, R x y u v w →
    Small B u ∧ Small B v ∧ Small B w ∧ ev (U x) u ∈ A ∧ ev (U y) v ∈ A ∧
      ev (U (x+y)) w ∈ A ∧ ev (U x) u + ev (U y) v + ev (U (x+y)) w = 0

def trim (R : Rel H d) (E : H × H → Prop) : Rel H d :=
  fun x y u v w => ¬ E (x,y) ∧ R x y u v w

omit [Fintype H] in
lemma Valid.trim {B : ℕ} {U : H → Fin d → V} {A : Finset V} {R : Rel H d}
    (h : Valid B U A R) (E : H × H → Prop) : Valid B U A (Network.trim R E) :=
  fun x y u v w hr => h x y u v w hr.2

/-- All coefficients at z exposed by choosing t as the other recursive vertex. -/
def batch (R : Rel H d) (z t : H) (c : Vec d) :=
  ∃ u v, R t (z-t) u v c ∨ R z (t-z) c v u ∨ R (t-z) z v c u

def occ (R : Rel H d) (z : H) : Set (Vec d) := {c | ∃ t, batch R z t c}

def rat (c : Vec d) : Fin d → ℚ := fun i => c i

abbrev Space (d : ℕ) := Submodule ℚ (Fin d → ℚ)
def hull (S : Set (Vec d)) : Space d := Submodule.span ℚ (rat '' S)
def rk (W : Space d) : ℕ := Module.finrank ℚ W

lemma rk_le (W : Space d) : rk W ≤ d := by
  unfold rk
  exact W.finrank_le.trans (by rw [Module.finrank_pi, Fintype.card_fin])

lemma rk_mono {W W' : Space d} (h : W ≤ W') : rk W ≤ rk W' :=
  Submodule.finrank_mono h

lemma rk_lt {W W' : Space d} (h : W < W') : rk W < rk W' :=
  Submodule.finrank_lt_finrank_of_lt h

lemma hull_mono {S T : Set (Vec d)} (h : S ⊆ T) : hull S ≤ hull T :=
  Submodule.span_mono (Set.image_mono h)

lemma mem_hull {S : Set (Vec d)} {c : Vec d} (h : c ∈ S) : rat c ∈ hull S :=
  Submodule.subset_span (Set.mem_image_of_mem rat h)

lemma hull_le {S : Set (Vec d)} {W : Space d} (h : ∀ c ∈ S, rat c ∈ W) : hull S ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,hc,rfl⟩
  exact h c hc

omit [Fintype H] in
lemma batch_valid {B : ℕ} {U : H → Fin d → V} {A : Finset V} {R : Rel H d}
    (h : Valid B U A R) {z t : H} {c : Vec d} (hc : batch R z t c) :
    Small B c ∧ ev (U z) c ∈ A ∧ ∃ u v y, u ∈ occ R t ∧ Small B v ∧
      (y = z - t ∨ y = t - z) ∧ ev (U z) c = -(ev (U t) u + ev (U y) v) := by
  obtain ⟨u,v,r|r|r⟩ := hc
  · obtain ⟨_,hv,hw,_,_,ha,he⟩ := h _ _ _ _ _ r
    rw [add_sub_cancel] at ha he
    refine ⟨hw,ha,u,v,z-t,?_,hv,Or.inl rfl,?_⟩
    · exact ⟨z, c, v, Or.inr (Or.inl r)⟩
    · exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  · obtain ⟨hw,hv,_,ha,_,_,he⟩ := h _ _ _ _ _ r
    rw [add_sub_cancel] at he
    refine ⟨hw,ha,u,v,t-z,?_,hv,Or.inr rfl,?_⟩
    · exact ⟨z,c,v,Or.inl r⟩
    · exact eq_neg_of_add_eq_zero_left (by rw [add_comm (ev (U t) u),← add_assoc]; exact he)
  · obtain ⟨hv,hw,_,_,ha,_,he⟩ := h _ _ _ _ _ r
    rw [sub_add_cancel] at he
    refine ⟨hw,ha,u,v,t-z,?_,hv,Or.inr rfl,?_⟩
    · refine ⟨t-z,v,c,Or.inl ?_⟩
      rw [sub_sub_cancel]
      exact r
    · apply eq_neg_of_add_eq_zero_left
      rw [add_comm (ev (U t) u), ← add_assoc, add_comm (ev (U z) c)]
      exact he

end Cyclic.Network
end
