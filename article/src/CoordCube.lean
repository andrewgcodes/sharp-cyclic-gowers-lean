import CoordPoly

/-! Equivalence of Host–Kra cubes and weighted Boolean polynomials. -/
noncomputable section
namespace Cyclic.Coord
open Finset
set_option autoImplicit false
variable {a d : ℕ}

/-- Initial segment of an ordered Mal'cev expansion. -/
def cut (x : Vec d) (n : ℕ) : Vec d := fun i => if i.val < n then x i else 0

@[simp] lemma cut_zero (x : Vec d) : cut x 0 = 0 := by ext; simp [cut]
@[simp] lemma cut_full (x : Vec d) : cut x d = x := by ext i; simp [cut,i.isLt]

namespace Model
variable (G : Model d)

lemma cut_succ (x : Vec d) (i : Fin d) :
    cut x (i.val + 1) = G.mul (cut x i.val) (axis i (x i)) := by
  rw [G.ordered]
  · ext j
    by_cases hj : j = i
    · simp [hj, cut]
    by_cases h : j.val < i.val
    · simp [axis, hj, cut, h, Nat.lt_succ_of_lt h]
    · have h' : ¬j.val < i.val + 1 := by omega
      simp [axis, hj, cut, h, h']
  · intro j k hj hk
    rw [axis_support hk]
    by_contra h
    exact hj (if_neg (not_lt.mpr (le_of_not_ge h)))

/-- The front of the model is an actual ordered product of the one-parameter subgroups. -/
lemma ordered_induction {P : Vec d → Prop} (h0 : P 0)
    (step : ∀ x i, P (cut x i.val) → P (G.mul (cut x i.val) (axis i (x i)))) (x : Vec d) :
    P x := by
  suffices ∀ n : ℕ, n ≤ d → P (cut x n) by simpa using this d le_rfl
  intro n hn
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [G.cut_succ x ⟨n, hn⟩]
    exact step x _ (ih (by omega))

variable {G}
lemma Cube.const (G : Model d) (x : Vec d) : G.Cube (a := a) (fun _ => x) := by
  have h : G.level (0+0) x := fun _ h => by omega
  convert Cube.basic (G := G) (a := a) ∅ ∅ (by simp) (x := x) h using 1
  funext u
  simp [face]

lemma Cube.boolPoly {c : Vertex a → Vec d} (hc : G.Cube c) (i : Fin d) :
    BoolPoly (G.w i) (fun t => c t i) := by
  induction hc generalizing i with
  | @basic s t _ x hx =>
    by_cases hi : G.w i < s.card + t.card
    · have he : (fun u => face s t x u i) = (fun _ => (0 : ℝ)) := by
        funext u
        simp [face, ite_apply, hx i hi]
      rw [he]
      exact BoolPoly.const _
    simpa [face, ite_apply] using
      (BoolPoly.face_poly s t (x i)).weak (le_of_not_gt hi)
  | @mul f g _ _ ih ig =>
    exact (BoolPoly.grading a).prod (G := G) (p := f) (q := g) ih ig i
  | @inv f _ ih => exact (BoolPoly.grading a).inv (G := G) (p := f) ih i

lemma cube_axis (G : Model d) (i : Fin d) {f : Vertex a → ℝ} (hf : BoolPoly (G.w i) f) :
    G.Cube (fun u => axis i (f u)) := by
  induction hf with
  | term s hs r =>
    have h := Cube.basic (G := G) s ∅ (by simp)
      (G.level_mono (by simpa using hs : s.card + (∅ : Vertex a).card ≤ G.w i)
        (G.axis_level i r))
    convert h using 1
    funext u j
    by_cases hu : s ⊆ u <;> simp [axis,mono,face,hu]
  | add _ _ ih ig => simpa only [G.mul_axis] using ih.mul ig

theorem cube_iff (G : Model d) (c : Vertex a → Vec d) :
    G.Cube c ↔ ∀ i, BoolPoly (G.w i) (fun u => c u i) := by
  refine ⟨fun h => h.boolPoly, fun h => ?_⟩
  suffices ∀ n : ℕ, n ≤ d → G.Cube (fun u => cut (c u) n) by simpa using this d le_rfl
  intro n hn
  induction n with
  | zero => simpa using Cube.const (a := a) G 0
  | succ n ih =>
    let i : Fin d := ⟨n,hn⟩
    simpa only [← G.cut_succ] using
      (show G.Cube (fun u => cut (c u) i.val) from ih (by omega)).mul (G.cube_axis i (h i))

lemma Curve.cube {p : ℤ → Vec d} (hp : G.Curve p) (x : ℤ) (h : Fin a → ℤ) :
    G.Cube (fun u => p (affine x h u)) := by
  apply (G.cube_iff _).mpr
  intro i
  obtain ⟨q, hq, he⟩ := hp i
  simp only [he]
  exact (BoolPoly.grading a).eval (f := fun u => ((affine x h u : ℤ) : ℝ))
    (BoolPoly.affine_poly x h) q hq

lemma Curve.polynomial {p : ℤ → Vec d} (hp : G.Curve p) : G.Polynomial p :=
  fun _ x h => ⟨_, hp.cube x h, fun _ => .refl _⟩

variable {H K : Type} [AddCommGroup H] [AddCommGroup K]

lemma Polynomial.congr {p q : H → Vec d} (hp : G.Polynomial p)
    (he : ∀ n, G.EquivMod (p n) (q n)) : G.Polynomial q := by
  intro a x h
  obtain ⟨c,hc,e⟩ := hp a x h
  exact ⟨c,hc,fun u => (e u).trans (he _)⟩

lemma Polynomial.comp_add {p : H → Vec d} (hp : G.Polynomial p)
    (f : K →+ H) (b : H) : G.Polynomial (fun x => p (b + f x)) := by
  intro a x h
  simpa only [affine, map_add, map_sum, add_assoc] using
    hp a (b + f x) (fun j => f (h j))

lemma Polynomial.translate {p : H → Vec d} (hp : G.Polynomial p) (b : H) :
    G.Polynomial (fun x => p (b+x)) := hp.comp_add (AddMonoidHom.id H) b

lemma Polynomial.intCast {N : ℕ} {p : ZMod N → Vec d} (hp : G.Polynomial p) :
    G.Polynomial (fun x : ℤ => p (x : ZMod N)) := by
  simpa using hp.comp_add (Int.castRingHom (ZMod N)).toAddMonoidHom 0

lemma cube_power_sum (G : Model d) (g : Vec d) (h : Fin a → ℕ) (s : Vertex a) :
    G.Cube (fun t : Vertex a => G.pow g (∑ i ∈ s, if i ∈ t then h i else 0)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cube.const (a := a) G 0
  | @insert i s hi ih =>
    have h1 := Cube.basic (G := G) ({i} : Vertex a) ∅ (by simp)
      (x := G.pow g (h i)) (by simpa using G.level_one (G.pow g (h i)))
    convert h1.mul ih using 1
    funext t
    rw [sum_insert hi, pow_add]
    by_cases ht : i ∈ t <;> simp [face,ht]

lemma pow_mul (G : Model d) (g : Vec d) (m n : ℕ) :
    G.pow g (m*n) = G.pow (G.pow g m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, G.pow_add, ih, G.pow_succ (G.pow g m)]

lemma Linear.mod {N : ℕ} {g : Vec d} (hg : G.Linear N g) (n : ℕ) :
    G.EquivMod (G.pow g (n%N)) (G.pow g n) := by
  have he : G.pow g n = G.mul (G.pow g (n%N)) (G.pow (G.pow g N) (n/N)) := by
    rw [← G.pow_mul, ← G.pow_add, Nat.mod_add_div]
  rw [he]
  exact G.equiv_mul (G.pow_integral hg _) _

lemma Linear.natCast {N : ℕ} [NeZero N] {g : Vec d} (hg : G.Linear N g) (n : ℕ) :
    G.EquivMod (G.orbit g (n : ZMod N)) (G.pow g n) := by
  rw [orbit,ZMod.val_natCast]
  exact hg.mod _

theorem Linear.polynomial {N : ℕ} [NeZero N] {g : Vec d} (hg : G.Linear N g) :
    G.Polynomial (G.orbit (N := N) g) := by
  intro a x h
  have hc := (Cube.const G (G.pow g x.val)).mul (G.cube_power_sum g (fun j => (h j).val) univ)
  refine ⟨_,hc,fun u => ?_⟩
  simp only [sum_ite_mem, univ_inter, ← G.pow_add]
  simpa only [affine, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val] using
    (hg.natCast (x.val + ∑ j ∈ u, (h j).val)).symm

/-- A lattice-preserving filtered group morphism. -/
structure Hom {e : ℕ} (G : Model d) (J : Model e) where
  toFun : Vec d → Vec e
  mul : ∀ x y, toFun (G.mul x y) = J.mul (toFun x) (toFun y)
  level : ∀ n x, G.level n x → J.level n (toFun x)
  lattice : ∀ x, integral x → integral (toFun x)

namespace Hom
variable {e : ℕ} {J : Model e} (f : Hom G J)

@[simp] lemma zero : f.toFun 0 = 0 := J.level_four (f.level _ _ (G.level_zero _))

lemma inv (x : Vec d) : f.toFun (G.inv x) = J.inv (f.toFun x) := by
  symm
  apply J.inv_unique
  rw [← f.mul, G.mul_inv, f.zero]

lemma pow (x : Vec d) (n : ℕ) : f.toFun (G.pow x n) = J.pow (f.toFun x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [G.pow_succ, f.mul, ih, J.pow_succ]

lemma equiv {x y : Vec d} (h : G.EquivMod x y) : J.EquivMod (f.toFun x) (f.toFun y) := by
  rw [EquivMod, ← f.inv, ← f.mul]
  exact f.lattice _ h

lemma cube {c : Vertex a → Vec d} (hc : G.Cube c) : J.Cube (fun t => f.toFun (c t)) := by
  induction hc with
  | basic s t hst hx =>
    convert Cube.basic s t hst (f.level _ _ hx) using 1
    funext u
    simp only [face,apply_ite f.toFun,f.zero]
  | mul _ _ ih ig => simpa only [f.mul] using ih.mul ig
  | inv _ ih => simpa only [f.inv] using ih.inv

lemma polynomial {p : H → Vec d} (hp : G.Polynomial p) :
    J.Polynomial (fun n => f.toFun (p n)) := by
  intro a x h
  obtain ⟨c,hc,he⟩ := hp a x h
  exact ⟨_, f.cube hc, fun t => f.equiv (he t)⟩

lemma linear {g : Vec d} {N : ℕ} (h : G.Linear N g) : J.Linear N (f.toFun g) := by
  rw [Linear, ← f.pow]
  exact f.lattice _ h

end Hom
end Model
#print axioms Model.cube_iff
#print axioms Model.Curve.polynomial
#print axioms Model.Linear.polynomial
#print axioms Model.Hom.polynomial
end Cyclic.Coord
