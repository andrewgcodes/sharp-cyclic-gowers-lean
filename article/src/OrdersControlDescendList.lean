import OrdersControlDescend
import OrdersShortAgreementN

/-! Descent of a common dictionary. All integral multiples at the
selected point are folded into the list before the section is taken. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical
set_option autoImplicit false

variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e b L D : ℕ}

theorem Dict.restrict_single {F : Finset (H → ℝ)} (hF : Dict e L F) (r : X → H)
    (hL : L ≤ D) (hD : L * 3^e ≤ D)
    (h : ∀ f ∈ F, ∀ φ : H →+ H, NP e D (fun x => f (φ (r x)))) :
    ∃ F' : Finset (X → ℝ), Dict e D F' ∧ ∀ x z, N e L F {r x} z → N e D F' {x} z := by
  let A := forms {AddMonoidHom.id H} e
  let f' : (H → ℝ) × (H →+ H) → X → ℝ := fun p x => p.1 (p.2 (r x))
  let F' := (F ×ˢ A).image f'
  have ha : A.card ≤ 3^e := by simpa using forms_card {AddMonoidHom.id H} e
  have hf (f) (hf : f ∈ F) (φ) (hφ : φ ∈ A) :
      f' (f,φ) ∈ F' := mem_image_of_mem _ (mem_product.mpr ⟨hf,hφ⟩)
  refine ⟨F',⟨card_image_le.trans ?_,?_⟩,fun x z hz => ?_⟩
  · rw [card_product]
    exact (Nat.mul_le_mul hF.1 ha).trans hD
  · intro f hmem
    obtain ⟨⟨g,φ⟩,hm,rfl⟩ := mem_image.mp hmem
    exact h g (mem_product.mp hm).1 φ
  apply Span.enlarge (N.mono hz hL)
  intro u hu
  obtain ⟨f,hf',y,hy,rfl⟩ := mem_generators.mp hu
  let ev : (H →+ H) →+ H :=
    ⟨⟨fun φ => φ (r x),rfl⟩,fun _ _ => rfl⟩
  obtain ⟨φ,hφ,hv⟩ := hy.lift (φ := ev) (T := {AddMonoidHom.id H})
    (fun a ha => ⟨_,mem_singleton_self _,(mem_singleton.mp ha).symm⟩)
  have hφ' : φ ∈ A := mem_forms.mpr hφ
  refine mem_generators.mpr ⟨_,hf _ hf' _ hφ',?_⟩
  by_cases he : 1 ≤ e
  · exact ⟨x,(Span.atom (mem_singleton_self _)).mono he,congrArg f hv⟩
  have hz' : φ = 0 := by
    simpa only [A,show e = 0 by omega,forms,mem_singleton] using hφ'
  exact ⟨0,Span.nil,by rw [← hv,hz'];rfl⟩

theorem NP.descend_affine (e b : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {M N L : ℕ} [NeZero N], 2 ≤ L →
      ∀ {H X : Type} [AddCommGroup H] [AddCommGroup X]
        (α : X →+ (Fin b → ZMod N)) (w : Fin b → ZMod N)
        (v : Fin b → ZMod M) (β : (Fin b → ZMod M) →+ H) (u : H)
        {f : H → ℝ}, NP e L f → NP e (L^C) (fun x : X =>
          f (u + β (fun i => (↑((w + α x) i).val : ZMod M) + v i))) := by
  obtain ⟨C,hC,h⟩ := NP.descend e b
  exact ⟨C,hC,fun {M N L} _ hL _ _ _ _ α w v β u _ hf =>
    (h (N := N) hL v (hf.comp_add β u)).comp_add α w⟩

theorem Dict.descend (e b : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {M n L : ℕ} [NeZero n], 2 ≤ L →
      ∀ (v : Fin b → ZMod M) {F : Finset ((Fin b → ZMod M) → ℝ)}, Dict e L F →
        ∃ F' : Finset ((Fin b → ZMod n) → ℝ), Dict e (L^C) F' ∧
          ∀ x z, N e L F {fun i => (↑(x i).val : ZMod M) + v i} z → N e (L^C) F' {x} z := by
  obtain ⟨C,hC,h⟩ := NP.descend e b
  refine ⟨C+2*e,by omega,?_⟩
  intro M n L _ hL v F hF
  have h₁ : L ≤ L^C := Nat.le_self_pow (by omega) _
  have h₂ : 3 ≤ L^2 := by nlinarith
  refine hF.restrict_single (Multi.sectionAt n v) (Nat.le_self_pow (by omega) _) ?_ ?_
  · rw [pow_add,pow_mul]
    exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ _)
  intro f hf φ
  exact (h (N := n) hL v ((hF.2 _ hf).comp φ)).mono
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

#print axioms NP.descend_affine
#print axioms Dict.descend
end Cyclic.Orders.Agreement
end
