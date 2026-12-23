import ControlCollect

/-!
# Polarization of cross polynomials of weight at most three

The two second differences recover the symmetric trilinear terms.
Subtracting their diagonals leaves the bilinear part.
-/
noncomputable section
namespace Cyclic.Control
open Coord
set_option autoImplicit false
variable {d : ℕ}

abbrev Fn (d : ℕ) := Vec d → Vec d → ℝ
abbrev Fn₃ (d : ℕ) := Vec d → Vec d → Vec d → ℝ

def polarL (f : Fn d) (x u y : Vec d) : ℝ :=
  (f (x + u) y - f x y - f u y) / 2

def polarR (f : Fn d) (x y v : Vec d) : ℝ :=
  (f x (y + v) - f x y - f x v) / 2

def quad (f : Fn d) (x y : Vec d) : ℝ :=
  f x y - polarL f x x y - polarR f x y y

lemma reassemble (f : Fn d) (x y : Vec d) :
    f x y = quad f x y + polarL f x x y + polarR f x y y := by
  unfold quad
  ring

def Lin (f : Vec d → ℝ) : Prop :=
  ∀ (x u : Vec d) (a : ℝ), f (x + a • u) = f x + a * f u

namespace Lin
variable {f g : Vec d → ℝ}

lemma add (hf : Lin f) (hg : Lin g) : Lin (fun x => f x + g x) := by
  intro x u a
  simp only [hf x u a, hg x u a]
  ring

lemma scale (hf : Lin f) (r : ℝ) : Lin (fun x => r * f x) := by
  intro x u a
  simp only [hf x u a]
  ring

lemma sub (hf : Lin f) (x u : Vec d) : f (x - u) = f x - f u := by
  simpa [sub_eq_add_neg] using hf x u (-1)

lemma linear (hf : Lin f) : IsLinearMap ℝ f := by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  exact ⟨fun x y => by simpa using hf x y 1,fun a x => by simpa [h0] using hf 0 x a⟩

end Lin

structure Bi (b : Fn d) : Prop where
  fst : ∀ y, Lin (fun x => b x y)
  snd : ∀ x, Lin (fun y => b x y)

structure Tri (t : Fn₃ d) : Prop where
  fst : ∀ y z, Lin (fun x => t x y z)
  snd : ∀ x z, Lin (fun y => t x y z)
  thd : ∀ x y, Lin (fun z => t x y z)

lemma Bi.add {b c : Fn d} (hb : Bi b) (hc : Bi c) : Bi (fun x y => b x y + c x y) :=
  ⟨fun y => (hb.fst y).add (hc.fst y), fun x => (hb.snd x).add (hc.snd x)⟩

lemma Bi.scale {b : Fn d} (hb : Bi b) (r : ℝ) : Bi (fun x y => r * b x y) :=
  ⟨fun y => (hb.fst y).scale r, fun x => (hb.snd x).scale r⟩

lemma Tri.add {t u : Fn₃ d} (ht : Tri t) (hu : Tri u) :
    Tri (fun x y z => t x y z + u x y z) :=
  ⟨fun y z => (ht.fst y z).add (hu.fst y z), fun x z => (ht.snd x z).add (hu.snd x z),
    fun x y => (ht.thd x y).add (hu.thd x y)⟩

lemma Tri.scale {t : Fn₃ d} (ht : Tri t) (r : ℝ) : Tri (fun x y z => r * t x y z) :=
  ⟨fun y z => (ht.fst y z).scale r, fun x z => (ht.snd x z).scale r,
    fun x y => (ht.thd x y).scale r⟩

structure Shape (f : Fn d) : Prop where
  q : Bi (quad f)
  l : Tri (polarL f)
  r : Tri (polarR f)

namespace Shape
variable {f g : Fn d}

lemma add (hf : Shape f) (hg : Shape g) : Shape (fun x y => f x y + g x y) := by
  have hl : polarL (fun x y => f x y + g x y) =
      (fun x u y => polarL f x u y + polarL g x u y) := by
    funext x u y
    simp only [polarL]
    ring
  have hr : polarR (fun x y => f x y + g x y) =
      (fun x y v => polarR f x y v + polarR g x y v) := by
    funext x y v
    simp only [polarR]
    ring
  have hq : quad (fun x y => f x y + g x y) = (fun x y => quad f x y + quad g x y) := by
    funext x y
    simp only [quad, hl, hr]
    ring
  constructor
  · rw [hq]
    exact hf.q.add hg.q
  · rw [hl]
    exact hf.l.add hg.l
  · rw [hr]
    exact hf.r.add hg.r

lemma scale (hf : Shape f) (r : ℝ) : Shape (fun x y => r * f x y) := by
  have hl : polarL (fun x y => r * f x y) = (fun x u y => r * polarL f x u y) := by
    funext x u y
    simp only [polarL]
    ring
  have hr : polarR (fun x y => r * f x y) = (fun x y v => r * polarR f x y v) := by
    funext x y v
    simp only [polarR]
    ring
  have hq : quad (fun x y => r * f x y) = (fun x y => r * quad f x y) := by
    funext x y
    simp only [quad, hl, hr]
    ring
  constructor
  · rw [hq]
    exact hf.q.scale r
  · rw [hl]
    exact hf.l.scale r
  · rw [hr]
    exact hf.r.scale r

lemma zero : Shape (d := d) (fun _ _ => 0) := by
  constructor <;> constructor <;> intros <;> intro x u a <;> simp [quad,polarL,polarR]

lemma pair (i j : Fin d) : Shape (fun x y => x i * y j) := by
  constructor <;> constructor <;> intros <;> intro x u a <;>
    simp only [quad,polarL,polarR,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 800000 in
lemma left (i j k : Fin d) : Shape (fun x y => x i * (x j * y k)) := by
  constructor <;> constructor <;> intros <;> intro x u a <;>
    simp only [quad,polarL,polarR,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 800000 in
lemma right (i j k : Fin d) : Shape (fun x y => y i * (x j * y k)) := by
  constructor <;> constructor <;> intros <;> intro x u a <;>
    simp only [quad,polarL,polarR,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end Shape

variable (G : Model d)

lemma cross_two {n : ℕ} {f : Fn d} (hf : Cross G.w n f) (hn : n ≤ 2) (P : Fn d → Prop)
    (hz : P (fun _ _ => 0)) (hp : ∀ i j, P (fun x y => x i * y j))
    (hs : ∀ {g}, P g → ∀ r : ℝ, P (fun x y => r * g x y))
    (ha : ∀ {g h}, P g → P h → P (fun x y => g x y + h x y)) :
    P f := by
  induction hf with
  | zero => exact hz
  | pair i j => exact hp i j
  | @left k g i hg _ | @right k g i hg _ =>
    have h : ∀ x y, g x y = 0 := fun x y =>
      G.cross_vanish hg (G.level_one x) (G.level_one y) (by have := G.positive i; omega)
    simpa only [h,mul_zero] using hz
  | scale r _ ih => exact hs (ih hn) r
  | add _ _ ih ig => exact ha (ih hn) (ig hn)
  | mono h _ ih => exact ih (h.trans hn)

theorem polarize {n : ℕ} {f : Fn d} (hf : Cross G.w n f) (hn : n ≤ 3) : Shape f := by
  induction hf with
  | zero => exact Shape.zero
  | pair i j => exact Shape.pair i j
  | @left k g i hg _ | @right k g i hg _ =>
    have hk : k ≤ 2 := by have := G.positive i; omega
    first
    | apply cross_two G hg hk (fun h => Shape (fun x y => x i * h x y))
        (by simp only [mul_zero]; exact Shape.zero) (Shape.left i)
    | apply cross_two G hg hk (fun h => Shape (fun x y => y i * h x y))
        (by simp only [mul_zero]; exact Shape.zero) (Shape.right i)
    · intro f hf r
      simpa only [mul_left_comm _ r] using hf.scale r
    · intro f g hf hg
      simpa only [mul_add] using hf.add hg
  | scale r _ ih => exact (ih hn).scale r
  | add _ _ ih ig => exact (ih hn).add (ig hn)
  | mono h _ ih => exact ih (h.trans hn)

#print axioms polarize
end Cyclic.Control
