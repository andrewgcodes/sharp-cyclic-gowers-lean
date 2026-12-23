import OrdersFlagBoxDefs

/-! A joint observation may be translated or conjugated without
changing its budget. Products concatenate the two orbit families. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Gowers
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {p k B B' R R' S n n' : ℕ} {f g : ZMod p → ℂ}

namespace Observation

theorem mono (h : Observation k B R n f) (hB : B ≤ B') (hR : R ≤ R') (hn : n ≤ n') :
    Observation k B' R' n' f := by
  intro a
  obtain ⟨b,hb,d,G,u,hh,he⟩ := h a
  refine ⟨b,hb.trans hR,d,G,u,?_,?_⟩
  · intro i
    obtain ⟨hd,hk,hp,hr,hc⟩ := hh i
    refine ⟨hd.trans hB,hk,fun j l m => (hp j l m).trans (Nat.cast_le.mpr hB),?_,hc⟩
    intro j l m
    obtain ⟨q,hq,hq₁,hq₂⟩ := hr j l m
    exact ⟨q,hq,hq₁.trans hB,hq₂.trans hB⟩
  intro x y δ hδ hxy
  exact (he x y δ hδ hxy).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hn) hδ)

theorem «conj» (h : Observation k B R n f) :
    Observation k B R n (fun x => conj (f x)) := by
  intro a
  obtain ⟨b,hb,d,G,u,hh,he⟩ := h a
  refine ⟨b,hb,d,G,u,hh,?_⟩
  intro x y δ hδ hxy
  rw [← map_sub,Complex.norm_conj]
  exact he x y δ hδ hxy

theorem translate (h : Observation k B R n f) (c : ZMod p) :
    Observation k B R n (fun x => f (x+c)) := by
  intro a
  simpa only [add_assoc] using h (a+c)

private abbrev Orbit := Σ d : ℕ, Nil.Model d × (ℤ → Nil.Vec d)

theorem mul (hf : Bdd f) (hg : Bdd g)
    (h : Observation k B R n f) (h' : Observation k B S n g) :
    Observation k B (R+S) (n+1) (fun x => f x * g x) := by
  intro a
  obtain ⟨b,hb,d,G,u,h₁,e₁⟩ := h a
  obtain ⟨c,hc,d',G',u',h₂,e₂⟩ := h' a
  let w : Fin (b+c) → Orbit := Fin.addCases
    (motive := fun _ => Orbit)
    (fun i => ⟨d i,G i,u i⟩) (fun j => ⟨d' j,G' j,u' j⟩)
  refine ⟨b+c,Nat.add_le_add hb hc,fun i => (w i).1,fun i => (w i).2.1,fun i => (w i).2.2,?_,?_⟩
  · let ok (t : Orbit) := t.1 ≤ B ∧ t.2.1.step ≤ k ∧ t.2.1.PresentationHeight B ∧
      t.2.1.Rationality B ∧ t.2.1.Curve t.2.2
    intro i
    change ok (w i)
    cases i using Fin.addCases with
    | left j => simpa only [w,Fin.addCases_left] using h₁ j
    | right j => simpa only [w,Fin.addCases_right] using h₂ j
  intro x y δ hδ hxy
  let close (t : Orbit) := t.2.1.dist (t.2.2 x.val) (t.2.2 y.val) ≤ δ
  change ∀ i, close (w i) at hxy
  have h₃ := e₁ x y δ hδ (fun i => by
    simpa only [w,Fin.addCases_left] using hxy (Fin.castAdd c i))
  have h₄ := e₂ x y δ hδ (fun j => by
    simpa only [w,Fin.addCases_right] using hxy (Fin.natAdd b j))
  rw [show f (x+a) * g (x+a) - f (y+a) * g (y+a) =
    (f (x+a) - f (y+a))*g (x+a) + f (y+a)*(g (x+a) - g (y+a)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,pow_succ,mul_two,add_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans h₃)
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans h₄)

#print axioms mono
#print axioms Observation.conj
#print axioms translate
#print axioms mul
end Observation
end Cyclic.Orders.Flag
end
