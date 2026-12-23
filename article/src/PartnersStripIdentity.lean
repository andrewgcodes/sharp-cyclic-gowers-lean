import PartnersStripResidue

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {p j m : ℕ} {X Y : H p j → ℚ}


lemma Char.pull {U : Type} [AddCommGroup U] {f : G → ℚ} (hf : Char m f) (φ : U →+ G) :
    Char m (fun x => f (φ x)) := by
  refine ⟨by simp only [map_zero,hf.1],fun _ => hf.2.1 _,?_⟩
  intro x y
  rw [defect,map_add]
  exact hf.2.2 _ _

lemma plane_def (f : G → ℚ) (x b c : G) :
    plane f x b c = defect f x b - defect f (x+c) b := by
  unfold plane defect
  rw [show x+c+b=x+b+c by abel]
  abel

lemma Whole.plane {f : G → ℚ} (h : ∀ u, Whole (f u)) (x b c : G) :
    Whole (plane f x b c) :=
  ((h x).sub (h (x+b))).sub ((h (x+c)).sub (h (x+b+c)))

def diff (X : H p j → ℚ) (z : J p j) := X (ρ p j z) - X₀ X z

def mult (X : H p j → ℚ) (a : J p j) (l : ℚ) (u : J p j) :=
  l + X (ρ p j (u+a)) - X (ρ p j u)

def discrepancy (X Y : H p j → ℚ) (a : J p j) (l : ℚ) (u : J p j) :=
  Cube.deriv (Z X Y) a u - mult X a l u * Y (ρ p j u) -
    Y (ρ p j a) * diff X (u+a) + (l + X₀ X a) * Y (ρ p j u)

variable [NeZero p]

theorem discrepancy_int (hX : Char m X) (hY : Char m Y) (a : J p j)
    (l : ℚ) (u : J p j) : Whole (discrepancy X Y a l u) := by
  have hf (t : J p j) : Whole (Z X Y t - Y (ρ p j t) * diff X t) :=
    Whole.fract _
  have hy : Whole (Y (ρ p j u) + Y (ρ p j a) - Y (ρ p j (u+a))) :=
    (hY.pull (ρ p j)).2.2 u a
  have hi := (((hf (u+a)).sub (hf u)).sub (hy.mul (hX.represent (u+a)))).add
    (hX.multiple u a (hY.times (ρ p j u)))
  convert hi using 1
  unfold discrepancy mult diff Cube.deriv defect
  ring

theorem carry_int (hX : Char m X) (hY : Char m Y) (x a b c : J p j)
    (l : ℚ) (hl : Whole (l + X (ρ p j a))) :
    Whole (delta (Z X Y) (x,a,b,c) +
      plane (fun u => mult X a l u * Y (ρ p j u)) x b c +
      plane (fun u => X (ρ p j u)) (x+a) b c * Y (ρ p j a)) := by
  have hi := Whole.plane (discrepancy_int hX hY a l) x b c
  have hc : Whole (l + X₀ X a) := by
    convert hl.sub (hX.represent a) using 1
    abel
  have hy := hc.mul ((hY.pull (ρ p j)).plane_int x b c)
  have hx : Whole (plane (X₀ X) (x+a) b c * Y (ρ p j a)) := by
    rw [plane_def,sub_mul]
    exact (hX.multiple _ _ (hY.times _)).sub (hX.multiple _ _ (hY.times _))
  rw [delta_deriv]
  convert (hy.sub hi).add hx using 1
  simp only [discrepancy,diff,Cube.plane,show x+b+a=x+a+b by abel,
    show x+c+a=x+a+c by abel,show x+b+c+a=x+a+b+c by abel]
  ring

#print axioms discrepancy_int
#print axioms carry_int

end Cyclic.Partners.Strip
end
