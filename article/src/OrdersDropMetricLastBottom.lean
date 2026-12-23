import OrdersDropMetricLastInput
import OrdersDropMetricLastLift

noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n t d e L l : ℕ} {S : H → Prop} {f : H → V} {B : Balls V}
  {P : Fin e → V} {A : Finset V}
variable {m : ℕ}

def inflate (L : ℕ) := L + (L+1)*L + space (start L)
def loss := 10*(1+agreement)
def outer (m : ℕ) := factor m * loss

lemma loss_ge : 1 ≤ loss := by unfold loss; omega
lemma outer_ge (m : ℕ) : 1 ≤ outer m := Nat.mul_pos (factor_ge m) loss_ge

lemma inflate_growth : Growth inflate := by
  have h := Growth.base
  have one := Growth.const 1
  have two := Growth.const 2
  have three := Growth.const 3
  have i : Growth init := h.add ((h.add one).mul (h.add h))
  obtain ⟨c,hc⟩ := Single.growth
  have g : Growth (fun L => Single.budget (init L)) := by
    obtain ⟨b,hb⟩ := i.pow c
    exact ⟨b,fun L hL => (hc (init L) (hL.trans (by have := init_ge hL; omega))).trans (hb L hL)⟩
  have s : Growth start := (i.add g).add (g.mul (h.add h))
  have k := ((Growth.const 10).mul s).add three
  have k' := k.pow 100
  exact (h.add ((h.add one).mul h)).add ((s.add (k'.mul k)).add ((three.mul k').add two))

omit [AddCommGroup H] [Fintype H] [Module ℚ V] in
lemma near_one (hl : n ≤ L) (x : V) (h : (combined B t L P).near n x) :
    (combined B (inflate L*t) (inflate L) P).near 1 x :=
  to_combined ((from_combined h).mono
    (Nat.mul_le_mul_right _ (by unfold inflate; omega)) (fun _ hh =>
      hh.mono ((Nat.mul_le_mul_left (L+1) hl).trans (by unfold inflate; omega))))

lemma bottom (hn : 2 ≤ n) (hl : n ≤ L) (he : e ≤ L) (hB : Short.Lift.Stable B)
    (ha : A.card ≤ 2^(L+1)) (hp : ∀ i, P i ∈ A) (hx : ∀ x, f x ∈ A)
    (hf : Palette (combined B t L P) n f) :
    let C := combined B (inflate L*t) (inflate L) P
    ∃ g : H → V, Base 0 (loss*n) (inflate L) (C.near (loss*n)) (fun x _ => g x) ∧
      (∀ x, Uses (inflate L) A (g x)) ∧
      Err 0 0 (loss*n) (C.near (loss*n)) (fun _ x _ => f x - g x) := by
  obtain ⟨S,d,U,v,_,hd,hu,hv,hh,hq⟩ := initial hn hl he ha hp hx hf
  obtain ⟨g,hg,huse,hpr⟩ := project_extend hB hn hd hu v hv hh hq
  let C := combined B (inflate L*t) (inflate L) P
  have hs : space (start L) ≤ inflate L := Nat.le_add_left _ _
  have hn' : 1 ≤ n := by omega
  have hn'' : n ≤ agreement*n := Nat.le_mul_of_pos_left _ agree_ge
  have hm : agreement*n ≤ loss*n := Nat.mul_le_mul_right _ (by unfold loss; omega)
  have hpal : Palette C n f := by
    obtain ⟨G,hG⟩ := hf
    refine ⟨G,fun a b => ?_⟩
    obtain ⟨i,hi⟩ := hG a b
    exact ⟨i,C.mono hn' (near_one hl _ hi)⟩
  have hr : Regular (agreement*n) g := by
    obtain ⟨d,_,Y,M,hY,_,he⟩ := hg
    have eg : g = fun x => M (Y x) := funext he
    rw [eg]
    exact hY.map M
  have hgood : eps (agreement*n) ≤ pr (fun x => C.near (agreement*n) (f x - g x)) :=
    hpr.trans (pr_mono fun _ h => C.mono (hn'.trans hn'')
      (to_combined (h.mono (Nat.mul_le_mul_right _ hs) (fun _ h => h.mono hs))))
  obtain ⟨G,hG⟩ := all_errors hpal hn hr hgood
  have hle : 10*(n+agreement*n) = loss*n := by unfold loss; ring
  have hz : ∃ H₀ : Ordered.Idx (loss*n) → V, ∀ x, ∃ i, C.near (loss*n) (f x - g x - H₀ i) := by
    rw [← hle]
    exact ⟨G,hG⟩
  obtain ⟨G',hG'⟩ := hz
  choose i hi using hG'
  let embed : V →ₗ[ℚ] Row 0 H V := LinearMap.pi (fun _ => LinearMap.id)
  exact ⟨g,⟨(hg.mono hm hs).map embed,trivial⟩,fun x => (huse x).mono hs,
    err_zero.mpr ⟨fun i _ => G' i,i,fun x => hi x⟩⟩

lemma replace (hn : 2 ≤ n) (hl : n ≤ L) (he : e ≤ L) (hB : Short.Lift.Stable B)
    (ha : A.card ≤ 2^(L+1)) (hp : ∀ i, P i ∈ A) {F : Row (m+1) H V} (hx : ∀ x, F x ∈ A)
    (hf : chain (combined B t L P) (m+1) n F) :
    let C := combined B (inflate L*t) (inflate L) P
    ∃ G : Tab m 0 H V, Coefficients.Table m 0 (outer m*n) (outer m*n*inflate L)
        (C.near (outer m*n)) G ∧ (∀ p x z, Uses (inflate L) A (G p x z)) ∧
      Err m 0 (outer m*n) (C.near (outer m*n)) (snocTable F - G) := by
  let C := combined B (inflate L*t) (inflate L) P
  choose g hg hu he' using fun p => bottom hn hl he hB ha hp (fun x => hx _) (linePalette hf p)
  let G : Tab m 0 H V := fun p x _ => g p x
  have hn' : n ≤ loss*n := Nat.le_mul_of_pos_left _ loss_ge
  have h1 : 1 ≤ loss*n := le_trans (by omega : 1 ≤ n) hn'
  have hle : loss*n ≤ outer m*n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (factor_ge _))
  refine ⟨G,?_,fun p x _ => hu p x,(suffixErr (G:=snocTable F-G) he').mono hle (fun _ => C.mono hle)⟩
  rw [outer,mul_assoc (factor m) loss n]
  exact lift hf hn' h1 (fun x h => C.mono h1 (near_one hl x h)) hg he'

end Cyclic.Orders.Drop.Metric.Last
end
