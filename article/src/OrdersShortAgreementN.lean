import OrdersShortAgreementSpan

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

variable {S U : Finset H} {F J : Finset (H → ℝ)} {x : H} {z v : ℝ}

theorem mem_generators : z ∈ generators e F S ↔ ∃ f ∈ F, ∃ x, Span S e x ∧ f x = z := by
  simp [generators,mem_forms,and_assoc,exists_and_left]

lemma Dict.mono (h : Dict e L F) (hl : L ≤ m) : Dict e m F :=
  ⟨h.1.trans hl,fun f hf => (h.2 f hf).mono hl⟩

namespace N

theorem term {f : H → ℝ} (hf : f ∈ F) (hx : Span S e x) : N e L F S (f x) :=
  (Span.atom (mem_generators.mpr ⟨f,hf,x,hx,rfl⟩)).mono (Nat.one_le_two_pow)

theorem atom (hz : z ∈ generators e F S) : N e L F S z :=
  (Span.atom hz).mono (Nat.one_le_two_pow)

theorem zero : N e L F S 0 := Span.nil

theorem mono (hz : N e L F S z) (h : L ≤ m) : N e m F S z :=
  Span.mono hz (Nat.pow_le_pow_right (by decide) h)

theorem weaken (hz : N e L F S z) (he : e ≤ k) (hl : L ≤ m)
    (hf : F ⊆ J) (hs : S ⊆ U) : N k m J U z := by
  apply Span.enlarge (hz.mono hl)
  intro t ht
  obtain ⟨f,hf',x,hx,rfl⟩ := mem_generators.mp ht
  exact mem_generators.mpr ⟨f,hf hf',x,(hx.enlarge hs).mono he,rfl⟩

theorem enlarge (hz : N e L F S z) (hs : S ⊆ U) : N e L F U z :=
  hz.weaken le_rfl le_rfl (Subset.refl _) hs

theorem add (hz : N e L F S z) (hv : N e L F S v) : N e (L+1) F S (z+v) :=
  (Span.add hz hv).mono (by rw [pow_succ,mul_two])

theorem neg (hz : N e L F S z) : N e L F S (-z) := Span.neg hz

theorem sub (hz : N e L F S z) (hv : N e L F S v) : N e (L+1) F S (z-v) := by
  rw [sub_eq_add_neg];exact hz.add hv.neg

theorem zsmul (hz : N e L F S z) {a : ℤ} (ha : |a| ≤ (2:ℤ)^m) :
    N e (m+L) F S ((a:ℝ)*z) := by
  rw [← zsmul_eq_mul]
  apply (Span.zsmul hz a).mono
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (by exact_mod_cast (show (a.natAbs:ℤ) ≤ (2:ℤ)^m by simpa using ha))

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℝ} (hs : s.card ≤ 2^m)
    (h : ∀ i ∈ s, N e L F S (f i)) : N e (m+L) F S (∑ i ∈ s, f i) :=
  (Span.sum h).mono (by rw [pow_add];exact Nat.mul_le_mul_right _ hs)

theorem destr (hz : N e L F S z) :
    ∃ c : ↥(generators e F S) → ℤ, (∀ i, |c i| ≤ (2:ℤ)^L) ∧
      z = ∑ i, (c i:ℝ)*i.val := by
  obtain ⟨c,hc,he⟩ := Span.destr hz (Subtype.val : ↥(generators e F S) → ℝ)
    (fun a ha => ⟨⟨a,ha⟩,rfl⟩)
  exact ⟨c,by simpa using hc,by simpa only [zsmul_eq_mul] using he⟩

theorem of_sum {ι : Type} {s : Finset ι} {a : ι → ℤ} {f : ι → H → ℝ} {y : ι → H}
    (hs : s.card ≤ 2^m) (ha : ∀ i ∈ s, |a i| ≤ (2:ℤ)^L)
    (hf : ∀ i ∈ s, f i ∈ F) (hy : ∀ i ∈ s, Span S e (y i)) :
    N e (m+L) F S (∑ i ∈ s, (a i:ℝ)*f i (y i)) := by
  refine sum hs fun i hi => ?_
  simpa using (term (L := 0) (hf i hi) (hy i hi)).zsmul (ha i hi)

theorem replace (hz : N e L F S z) (h : ∀ f ∈ F, ∀ x, Span S e x → N k m J U (f x)) :
    N k (L+m) J U z := by
  unfold N
  rw [pow_add]
  apply Span.bind hz
  intro t ht
  obtain ⟨f,hf,x,hx,rfl⟩ := mem_generators.mp ht
  exact h f hf x hx

end N

end Cyclic.Orders.Agreement
end
