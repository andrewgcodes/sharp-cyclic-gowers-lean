import OrdersHistoricalSections

/-! The reference cut is performed after the shifts and joint
charts have been fixed. The three projected restrictions do not
change the domain available for the historical words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {p n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

lemma Readable.extend {P Q : ZMod p → Prop} {g : ZMod p → V}
    (h : Readable n P g) (hq : ∀ x, Q x → P x) (hn : n ≤ m) :
    Readable m Q g := by
  obtain ⟨r,Z,U,c,hZ,h⟩ := h.trim hq
  exact ⟨r,Z,U,c,hZ.mono hn,h⟩

lemma smaller {H W : Type} [AddCommGroup H] [AddCommGroup W] {P Q : H → Prop}
    {g : H → W} (h : Freiman P g) (hq : ∀ x, Q x → P x) : Freiman Q g :=
  fun x y z w hx hy hz hw => h x y z w (hq _ hx) (hq _ hy) (hq _ hz) (hq _ hw)

lemma axes {H : Type} {D E : Point H → Prop} (h : ∀ z, E z → D z)
    (e : Point H ≃ Point H) : ∀ x, axisDom e E x → axisDom e D x := by
  rintro x ⟨y,hy⟩
  exact ⟨y,h _ hy⟩

set_option maxHeartbeats 800000 in
theorem reference_lifts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (D : Point (ZMod p) → Prop)
      (R S T : ZMod p → ZMod p → V), eps (A*n) ≤ pr D →
      Separate (fstDom D) R → Separate (sndDom D) S → Separate (trdDom D) T →
    ∃ a b c E, eps (C*n) ≤ pr E ∧
      (∀ z, E z → Cross (fun y => D y ∧ DenseAt (A*n+3) D y) a b c z) ∧
      Readable (C*n) (axisDom (Equiv.refl _) E) (fun x => (S x c,T x b)) ∧
      Readable (C*n) (axisDom (rot (ZMod p)).symm E) (fun y => (R y c,T a y)) ∧
      Readable (C*n) (axisDom (rot (ZMod p)) E) (fun z => (R b z,S a z)) := by
  obtain ⟨J,_,H₁⟩ := read_axis (V:=V × V) ((A+1)*8)
  obtain ⟨K,_,H₂⟩ := read_axis (V:=V × V) J
  obtain ⟨L,hL,H₃⟩ := read_axis (V:=V × V) K
  let C := J+K+L
  refine ⟨C,by unfold C;omega,fun n hn p _ D R S T hd hR hS hT => ?_⟩
  obtain ⟨a,b,c,h₀⟩ := historical D hd
  let E := Cross (fun y => D y ∧ DenseAt (A*n+3) D y) a b c
  have he : eps ((A+1)*8*n) ≤ pr E := by
    apply (eps_le _).trans h₀
    rw [Nat.mul_right_comm (A+1) 8 n,add_mul A 1 n,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := sections (a:=a) (b:=b) (c:=c) (E:=E) hR hS hT
    (fun _ hv => Cross.mono (fun _ h => h.1) hv)
  obtain ⟨E₁,hu,hu',hu''⟩ := H₁ n hn (Equiv.refl _) E _ he h₁
  obtain ⟨E₂,hv,hv',hv''⟩ := H₂ n hn (rot _).symm E₁ _ hu'
    (smaller h₂ (axes hu _))
  obtain ⟨E₃,hw,hw',hw''⟩ := H₃ n hn (rot _) E₂ _ hv'
    (smaller h₃ (axes (fun z hz => hu z (hv z hz)) _))
  have hle (k) (hk : k ≤ C) := Nat.mul_le_mul_right n hk
  refine ⟨a,b,c,E₃,(eps_le (hle L (by unfold C;omega))).trans hw',
    fun z hz => hu z (hv z (hw z hz)),?_,?_,?_⟩
  · exact hu''.extend (axes (fun z hz => hv z (hw z hz)) _) (hle J (by unfold C;omega))
  · exact hv''.extend (axes hw _) (hle K (by unfold C;omega))
  exact hw''.extend (fun _ hx => hx) (hle L (by unfold C;omega))

#print axioms reference_lifts
end Cyclic.Orders.Joint.Response
end
