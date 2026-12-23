import U3ControlGate

/-! Rounding one Heisenberg velocity, and estimating the correction.
The auxiliary centre need not be bounded. Only its change occurs. -/
noncomputable section
namespace Cyclic.U3.Period
open Control.Period
set_option autoImplicit false

structure Speed where
  a : ℝ
  b : ℝ
  c : ℝ

def Speed.center (w : Speed) (u : ℝ) := w.c*u + w.a*w.b*u^2/2

def Speed.Integral (w : Speed) := (∃ n : ℤ, w.a = n) ∧
  (∃ n : ℤ, w.b = n) ∧ ∃ n : ℤ, w.center 1 = n

structure Correction where
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  ha : |a| ≤ 1
  hb : |b| ≤ 1
  hc : |c| ≤ 1
  hr : |r| ≤ 1

def Correction.center (w : Correction) (u z : ℝ) := w.c*u+w.r*u^2+z

def clock (l : ℤ) : Speed := ⟨1,2*l,0⟩

lemma clock_integral (l : ℤ) : (clock l).Integral := by
  refine ⟨⟨1,by simp [clock]⟩,⟨2*l,by simp [clock]⟩,⟨l,?_⟩⟩
  simp only [clock,Speed.center]
  ring

lemma fract_small (x : ℝ) : |x-⌊x⌋| ≤ 1 := by
  change |Int.fract x| ≤ 1
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

/-- The remainder of the mixed quadratic coefficient goes in the bounded
correction. Its integer part becomes the auxiliary clock velocity. -/
theorem split_speed (w : Speed) :
    ∃ (p : Speed) (l : ℤ) (q : Correction), p.Integral ∧ ∀ u : ℝ,
      q.a*u + p.a*u = w.a*u ∧ q.b*u + p.b*u = w.b*u ∧
      q.center u ((clock l).center u) + p.center u + (q.b*u)*(p.a*u) = w.center u := by
  let A : ℝ := ⌊w.a⌋
  let B : ℝ := ⌊w.b⌋
  let C : ℝ := ⌊w.c + A*B/2⌋ - A*B/2
  let Q := (w.a*w.b-A*B)/2 - (w.b-B)*A
  have hC : |w.c-C| ≤ 1 := by
    rw [show w.c-C = (w.c + A*B/2) - ⌊w.c + A*B/2⌋ by unfold C; ring]
    exact fract_small _
  refine ⟨⟨A,B,C⟩,⌊Q⌋,⟨w.a-A,w.b-B,w.c-C,Q-⌊Q⌋,
    fract_small _,fract_small _,hC,fract_small _⟩,?_,fun u => ?_⟩
  · exact ⟨⟨⌊w.a⌋,rfl⟩,⟨⌊w.b⌋,rfl⟩,
      ⟨⌊w.c + A*B/2⌋,by simp only [Speed.center,C]; ring⟩⟩
  dsimp only [Speed.center,Correction.center,clock,Q]
  exact ⟨by ring,by ring,by ring⟩

variable {u v η : ℝ}

lemma mul_small {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ η) : |a*b| ≤ η := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

lemma abs_unit (h : u ∈ UnitI) : |u| ≤ 1 := by simpa using unit_abs h

lemma square_diff (hu : u ∈ UnitI) (hv : v ∈ UnitI) (he : |v-u| ≤ η) :
    |v^2-u^2| ≤ 2*η := by
  rw [show v^2-u^2 = v*(v-u)+u*(v-u) by ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (mul_small (abs_unit hv) he)
    (mul_small (abs_unit hu) he))

lemma correction_bound (q : Correction) (hu : u ∈ UnitI) (hv : v ∈ UnitI)
    (he : |v-u| ≤ η) {x y z z₀ z₁ : ℝ} (hx : |x| ≤ η) (hy : |y| ≤ η) (hz : |z| ≤ η)
    (hz' : |z₁-z₀| ≤ 2*η) :
    |q.a*v+x-q.a*u| ≤ 9*η ∧ |q.b*v+y-q.b*u| ≤ 9*η ∧
    |q.center v z₁ + z + q.b*v*x + (-q.center u z₀ + q.b*u*(q.a*u)) +
      (q.b*v+y)*(-(q.a*u))| ≤ 9*η := by
  have hη := (abs_nonneg _).trans he
  have h₁ (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ η) :
      |a*v+b-a*u| ≤ 2*η := by
    rw [show a*v+b-a*u = a*(v-u)+b by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (mul_small ha he) hb)
  refine ⟨(h₁ _ _ q.ha hx).trans (by linarith),(h₁ _ _ q.hb hy).trans (by linarith),?_⟩
  have h₂ : |q.center v z₁ - q.center u z₀| ≤ 5*η := by
    rw [show q.center v z₁ - q.center u z₀ = q.c*(v-u) + q.r*(v^2-u^2) + (z₁-z₀)
      by unfold Correction.center; ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (mul_small q.hc he)
      (mul_small q.hr (square_diff hu hv he)))) hz').trans
    linarith
  have h₃ := mul_small (mul_small q.hb (abs_unit hv)) hx
  have h₄ := mul_small (mul_small q.ha (abs_unit hu)) (h₁ _ _ q.hb hy)
  rw [show q.center v z₁ + z + q.b*v*x + (-q.center u z₀ + q.b*u*(q.a*u)) +
      (q.b*v+y)*(-(q.a*u)) =
    (q.center v z₁ - q.center u z₀) + z + q.b*v*x - q.a*u*(q.b*v+y-q.b*u) by ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₂ hz)) h₃)) h₄).trans ?_)
  linarith

#print axioms split_speed
#print axioms correction_bound
end Cyclic.U3.Period
