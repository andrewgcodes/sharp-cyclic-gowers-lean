import OrdersPartnersQuantSample

noncomputable section
namespace Cyclic.Orders.Fibre
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers Gowers.Glue
variable {p s m k B : ℕ}

lemma near_mono {b c : ℝ} {q : List (Frame p s m)} {x y : X p s}
    (hn : near b q x y) (h : b ≤ c) : near c q x y := by
  induction q generalizing x y with
  | nil => trivial
  | cons a q ih =>
    rw [near] at hn ⊢
    exact ⟨hn.1.trans h,fun v => ⟨(hn.2 v).1.trans h,ih (hn.2 v).2⟩⟩

lemma pack_cons [NeZero p] (hB : 2 ≤ B) (hm : m ≤ B) (a : Frame p s m)
    (ha : Distance k B a.ρ) {q : List (Frame p s m)} {σ : DistFn p s}
    (hs : Distance k B σ) (hn : ∀ x y, near (σ x y) q x y) :
    ∃ ρ : DistFn p s, Distance k (((B^2)^sampleExponent k)^2) ρ ∧
      ∀ x y, near (ρ x y) (a::q) x y := by
  obtain ⟨τ,hτ,ht⟩ := ha.join hs hB
  have hb : B ≤ B^2 := by nlinarith
  have hc : B^2 ≤ (B^2)^sampleExponent k :=
    le_self_pow₀ (by omega) (by unfold sampleExponent; omega)
  obtain ⟨υ,hυ,hu⟩ := hτ.sample (hB.trans hb) (hm.trans hb) a
  obtain ⟨ρ,hρ,hr⟩ := (hτ.mono hc).join hυ (hB.trans (hb.trans hc))
  refine ⟨ρ,hρ,?_⟩
  intro x y
  rw [near]
  refine ⟨(ht x y).1.trans (hr x y).1,?_⟩
  intro v
  have h := (hu x y v).trans (hr x y).2
  exact ⟨(ht _ _).1.trans h,near_mono (hn _ _) ((ht _ _).2.trans h)⟩

theorem pack_length (k n : ℕ) : ∃ e : ℕ, 1 ≤ e ∧
    ∀ {p s B m : ℕ} [NeZero p], 2 ≤ B → m ≤ B → ∀ {ρ₀ : DistFn p s}, Distance k B ρ₀ →
    ∀ q : List (Frame p s m), q.length ≤ n → (∀ a ∈ q, Distance k B a.ρ) →
    ∃ ρ : DistFn p s, Distance k (B^e) ρ ∧ ∀ x y, near (ρ x y) q x y := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro p s B m _ _ _ ρ₀ h₀ q hq _
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hq)
    subst q
    exact ⟨ρ₀,by simpa using h₀,fun _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨e,he,ih⟩ := ih
    let j := e*2*sampleExponent k*2
    have hj : 1 ≤ j := by change 0 < j; have hpe : 0 < e := he; unfold j sampleExponent; positivity
    refine ⟨j,hj,?_⟩
    intro p s B m _ hB hm ρ₀ h₀ q hq hD
    cases q with
    | nil =>
      exact ⟨ρ₀,h₀.mono (le_self_pow₀ (by omega) (by omega)),fun _ _ => trivial⟩
    | cons a q =>
      obtain ⟨σ,hσ,hn⟩ := ih hB hm h₀ q (by simpa using hq)
        (fun b hb => hD b (List.mem_cons_of_mem _ hb))
      have hc : B ≤ B^e := le_self_pow₀ (by omega) (by omega)
      have ha := (hD a (by simp)).mono hc
      rw [show B^j = (((B^e)^2)^sampleExponent k)^2 by unfold j; rw [pow_mul,pow_mul,pow_mul]]
      exact pack_cons (hB.trans hc) (hm.trans hc) a ha hσ hn

theorem pack (r : ℕ) (_hr : 1 ≤ r) : Pack r := by
  obtain ⟨e,_,he⟩ := pack_length (r+1) (2^(r+1))
  refine ⟨e,?_⟩
  intro p d B m _ _ hd hB _ hm q hq hD
  have hle : q.length ≤ 2^(r+1) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hd)
    omega
  have hpos : 1 < (2:ℕ)^(d+1) := one_lt_pow₀ (by decide) (by omega)
  have hne : q ≠ [] := by intro h; rw [h,List.length_nil] at hq; omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil q hne
  exact he hB hm (hD a ha) q hle hD

#print axioms pack
#print axioms products

end Cyclic.Orders.Fibre
end
