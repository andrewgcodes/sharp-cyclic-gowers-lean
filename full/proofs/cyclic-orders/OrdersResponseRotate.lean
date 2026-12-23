import OrdersResponseUniform

/-! Rotate the missing coordinate to the first position. A
retained plane chart can always be restricted further, including
after rotations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {p : ℕ} [NeZero p] {V : Type} [AddCommGroup V] [Module ℝ V]
  {a b n m : ℕ}

def rot (H : Type) : Point H ≃ Point H where
  toFun t := (t.2.1,t.2.2,t.1)
  invFun t := (t.2.2,t.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def forward {H W : Type} (F : Point H → W) : Point H → W := F ∘ (rot H).symm

lemma pr_forward (D : Point (ZMod p) → Prop) : pr (forward D) = pr D :=
  Cube.pr_equiv (rot _).symm D

omit [NeZero p] [Module ℝ V] in
lemma Separate3.forwarded {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
    (h : Separate3 D F) : Separate3 (forward D) (forward F) :=
  ⟨fun c a => h.second a c,fun b a => h.third a b,fun b c => h.first b c⟩

omit [NeZero p] [Module ℝ V] in
lemma Separate3.restrict {D E : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
    (h : Separate3 D F) (he : ∀ a, E a → D a) : Separate3 E F where
  first b c a d x y ha hd hx hy := h.first b c a d x y (he _ ha) (he _ hd) (he _ hx) (he _ hy)
  second a c b d x y hb hd hx hy := h.second a c b d x y (he _ hb) (he _ hd) (he _ hx) (he _ hy)
  third a b c d x y hc hd hx hy := h.third a b c d x y (he _ hc) (he _ hd) (he _ hx) (he _ hy)

def Plane (n m : ℕ) (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → V) :=
  ∀ a, (∃ z : ZMod p × ZMod p, D (a,z)) →
    Chart n m (fun z => D (a,z)) (fun b c => F (a,b,c))

omit [NeZero p] in
lemma Plane.restrict {D E : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
    (h : Plane n m D F) (he : ∀ a, E a → D a) : Plane n m E F := by
  rintro a ⟨z,hz⟩
  exact (h a ⟨z,he _ hz⟩).restrict (fun w hw => he (a,w) hw)

lemma Plane.thin (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V},
      eps (A*t^b) ≤ pr D → Separate3 D F →
      ∃ E, (∀ z, E z → D z) ∧ eps ((A+1+C)*t^b) ≤ pr E ∧
        Plane (C*t^b) (C*t^(b+1)) E F := by
  obtain ⟨C,hC,h⟩ := choose_chart (V:=V) b hb (A+1) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨M,hM⟩ := h t ht
  refine ⟨M,?_⟩
  intro p _ hp D F he hf
  let P := fun a S => Chart (C*t^b) (C*t^(b+1)) S (fun b c => F (a,b,c))
  have hl : A*t^b+1 ≤ (A+1)*t^b := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  obtain ⟨E,hE,hd,hp⟩ := fit_sections (m:=C*t^b) D he P (fun a ha =>
    hM hp _ _ ((eps_le hl).trans ha) ⟨hf.third a,fun c => hf.second a c⟩)
  rw [add_mul (A+1) C]
  exact ⟨E,hE,(eps_le (Nat.add_le_add_right hl _)).trans hd,hp⟩

end Cyclic.Orders.Joint.Response
end
