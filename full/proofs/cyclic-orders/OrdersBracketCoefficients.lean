import OrdersBracketScalarPeriod
import OrdersPartnersBin

/-! Recover all multivariate binomial coefficients with the same
common denominator as the values, by integer interpolation. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

open Multi

def Expansion (s : ℕ) (D : ℝ) (f : Vec b → ℝ) :=
  ∃ c : Bin.Index (flat b s) → ℝ, Bin.Represents (flat b s) f c ∧
    (∀ i, s < wt i.val → c i = 0) ∧ ∀ i, ∃ z : ℤ, D * c i = z

theorem coefficients {f : Vec b → ℝ} (hf : (poly b).deg s f) (D : ℝ)
    (hi : ∀ n : Fin b → ℤ, ∃ z : ℤ, D * f (atZ n) = z) :
    Expansion s D f := by
  have hp : Bin.Form (flat b s) s f :=
    sub_poly (graded (flat b s)) (p := id) (Bin.Form.variable_at _) hf
  obtain ⟨c,hc,he⟩ := Bin.expansion hp (Nat.le_succ _)
  refine ⟨c,hc,fun i h => he i (by simpa [Bin.grade,Bin.weight,flat,wt] using h),?_⟩
  have hd : Bin.Represents (flat b s) (fun x => D*f x) (fun i => D*c i) := by
    intro x
    simp only [hc x,Finset.mul_sum,mul_assoc]
  apply hd.integral
  intro x hx
  choose n hn using hx
  have hxn : x = atZ n := funext hn
  rw [hxn]
  exact hi n

theorem orbit_coefficients [Fact (Nat.Prime p)] {G : Model d}
    {r : Domain p a b → Vec d} (hp : G.step < p) (hr : G.Polynomial r) (hr₀ : r 0 = 0) :
    ∃ g : Vec b → Vec d, Reg G g ∧ g 0 = 0 ∧
      (∀ n, G.EquivMod (g (atZ n)) (r (fun i => (n i : ZMod (p^a))))) ∧
      (∀ i, Expansion (G.w i) ((p:ℝ)^(a*G.w i)) (fun x => g x i)) := by
  obtain ⟨u,hu,he⟩ := modular hr
  have h₀ : integral (G.inv (u 0)) := by
    have h := he 0
    have hz : (fun i => ((0 : Fin b → ℤ) i : ZMod (p^a))) = 0 := by ext; simp
    have hzero : atZ (0 : I b) = 0 := by ext; simp [atZ]
    simpa only [hz,hzero,hr₀,Model.EquivMod,G.mul_zero] using h
  let g := fun x => G.mul (u x) (G.inv (u 0))
  have hg : Reg G g := hu.mul (fun _ => (poly b).const _)
  have hq (n : I b) : G.EquivMod (g (atZ n)) (r (fun i => (n i : ZMod (p^a)))) :=
    (G.equiv_mul h₀ _).symm.trans (he n)
  have hgi (n : I b) : integral (g (atZ ((p^a:ℕ) • n))) := by
    have h := (hq ((p^a:ℕ) • n)).symm
    rw [reduce_multiple,hr₀,Model.EquivMod,G.inv_zero,G.zero_mul] at h
    exact h
  have hl (n : I b) : G.Curve (fun t : ℤ => g (atZ (t • n))) := by
    simpa only [zero_add] using hg.line 0 n
  exact ⟨g,hg,G.mul_inv _,hq,fun i => coefficients (hg i) _
    (fun n => coordinate (g := fun x => g (atZ x)) hp hl hgi n i)⟩

theorem scalar_coefficients [Fact (Nat.Prime p)]
    {v : Domain p a b → ℝ} (hp : s < p) (hs : 1 ≤ s)
    (hv : ∀ c : Params (s+1) (Domain p a b), ∃ j : ℤ, alt (fun t => v (slot t c)) = j)
    (hv₀ : v 0 = 0) :
    ∃ q : Vec b → ℝ, (poly b).deg s q ∧ q 0 = 0 ∧
      (∀ n, ∃ z : ℤ, q (atZ n) - v (fun i => (n i : ZMod (p^a))) = z) ∧
      Expansion s ((p:ℝ)^a) q := by
  obtain ⟨u,hu,he⟩ := modular (NP.line_polynomial hs hv)
  let f : I b → ℝ := fun n => u (atZ n) 0
  have he' (n : I b) : ∃ z : ℤ, f n - v (fun i => (n i : ZMod (p^a))) = z := by
    obtain ⟨t,ht,het⟩ := Model.equiv_iff.mp (he n).symm
    obtain ⟨z,hz⟩ := ht 0
    have hh : v (fun i => (n i : ZMod (p^a))) + t 0 = f n := congrFun het 0
    exact ⟨z,by rw [← hh,add_sub_cancel_left,hz]⟩
  obtain ⟨z,hz⟩ := he' 0
  have hz' : u 0 0 = z := by
    have h₀ : (fun i => ((0 : I b) i : ZMod (p^a))) = 0 := by ext; simp
    have hzero : atZ (0 : I b) = 0 := by ext; simp [atZ]
    simpa only [f,h₀,hzero,hv₀,sub_zero] using hz
  let q := fun x => u x 0 - u 0 0
  have hq : (poly b).deg s q := (poly b).sub (hu 0) ((poly b).const _)
  refine ⟨q,hq,sub_self _,fun n => ?_,coefficients hq _ (fun n => ?_)⟩
  · obtain ⟨y,hy⟩ := he' n
    exact ⟨y-z,by rw [Int.cast_sub,← hy,← hz']; unfold q f; ring⟩
  obtain ⟨y,hy⟩ := scalar_denom (l := f) hp (fun x n => hu.line x n 0) he' hv₀ n
  exact ⟨y-(p:ℤ)^a * z,by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hy,← hz']
    exact mul_sub _ _ _⟩

#print axioms coefficients
#print axioms orbit_coefficients
#print axioms scalar_coefficients
end Cyclic.Orders.Agreement.Vertical
end
