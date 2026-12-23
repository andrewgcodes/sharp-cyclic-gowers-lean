import OrdersFlagDefs

/-! Closure of sums of functions missing a coordinate. All equalities
are in the real dual, before evaluation at an auxiliary shift. -/
noncomputable section
namespace Cyclic.Orders.Flag.Polar
open Finset
open NearFour (Vec)
open scoped Classical
set_option autoImplicit false
variable {p m r : ℕ}

abbrev Dual (m : ℕ) := Vec m →ₗ[ℝ] ℝ

def Lower (f : X p r → Dual m) :=
  ∃ b : Fin r → X p r → Dual m, Proper b ∧ ∀ h, f h = ∑ i, b i h

variable {f g : X p r → Dual m}

lemma Lower.omit_at (i : Fin r) (h : ∀ x a, f (Function.update x i a) = f x) :
    Lower f := by
  refine ⟨fun j x => if j=i then f x else 0,?_,?_⟩
  · intro j x a
    by_cases e : j = i
    · subst j; simp only [if_true,h]
    simp only [if_neg e]
  intro x
  simp

lemma Lower.add (hf : Lower f) (hg : Lower g) : Lower (fun x => f x + g x) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hq⟩ := hg
  refine ⟨fun i x => a i x+b i x,?_,?_⟩
  · intro i x y
    simp only [ha i x y,hb i x y]
  intro x
  simp only [sum_add_distrib,he,hq]

lemma Lower.smul (hf : Lower f) (a : ℝ) : Lower (fun x => a • f x) := by
  obtain ⟨b,hb,he⟩ := hf
  refine ⟨fun i x => a • b i x,?_,?_⟩
  · intro i x y
    simp only [hb i x y]
  intro x
  simp only [he,smul_sum]

lemma Lower.sum {I : Type} (s : Finset I) (F : I → X p r → Dual m)
    (hF : ∀ i ∈ s, Lower (F i)) : Lower (fun x => ∑ i ∈ s, F i x) := by
  unfold Lower at hF
  choose! b hb he using hF
  refine ⟨fun j x => ∑ i ∈ s, b i j x,?_,?_⟩
  · intro j x y
    exact sum_congr rfl fun i hi => hb i hi j x y
  intro x
  rw [sum_comm]
  exact sum_congr rfl fun i hi => he i hi x

abbrev Choice (r : ℕ) := Fin r → Option (Fin r)

def permChoice (σ : Equiv.Perm (Fin r)) : Choice r := fun i => some (σ i)

lemma permChoice_inj : Function.Injective (@permChoice r) := by
  intro σ τ h
  exact Equiv.ext fun i => Option.some.inj (congrFun h i)

def full (r : ℕ) : Finset (Choice r) := univ.image permChoice

lemma missing {c : Choice r} (hc : c ∉ full r) : ∃ i, ∀ j, c j ≠ some i := by
  by_contra! h
  choose v hv using h
  have hinj : Function.Injective v := by
    intro i j he
    exact Option.some.inj ((hv i).symm.trans ((congrArg c he).trans (hv j)))
  let σ := Equiv.ofBijective v ⟨hinj,Finite.surjective_of_injective hinj⟩
  apply hc
  apply mem_image.mpr
  refine ⟨σ.symm,mem_univ _,?_⟩
  funext i
  exact (hv (σ.symm i)).symm.trans (congrArg c (σ.apply_symm_apply i))

#print axioms missing
end Cyclic.Orders.Flag.Polar
end
