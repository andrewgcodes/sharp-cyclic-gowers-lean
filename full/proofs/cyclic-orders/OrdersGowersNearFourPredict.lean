import OrdersGowersNearFourCharts
import OrdersGowersNearFourDigits

/-! Adjoin the characters supplied by the digit predictor. On the
selected set, the predicted integer offsets agree at close pairs.
Freezing the canonical cuts then identifies the actual displacement. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp Gowers
open scoped Classical BigOperators
set_option autoImplicit false

namespace Priority
variable {n p b r d : ℕ} [NeZero p] {Y : ZMod p → Vec r}
  {β : Fin r → ZMod p} {γ : Fin d → ZMod p} {ν : ZMod p → Vec r → ℝ}

theorem stable (hβ : ∀ i x, ∃ m : ℤ, Y x i = canonical β x i + m)
    (hp : U3.Predict.Good b univ (fun x => Y x - canonical β x) γ ν)
    (hn : 2*b+5+r+d ≤ n) :
    StableGrid n (fun x => Fin.append (Y x) (canonical γ x)) := by
  obtain ⟨S,hS,hs⟩ := capture hp
  obtain ⟨E,hE,he,hcuts⟩ := freeze β γ hS
  refine ⟨E,(eps_le (by omega)).trans hE,?_⟩
  intro x hx y hy v hv hnorm
  have hv' (i) : ‖v i‖ ≤ eps n := (norm_le_pi_norm v i).trans hnorm
  have hv'' (i) : ‖v i‖ ≤ 1/4 :=
    (hv' i).trans ((eps_le (by omega : 2 ≤ n)).trans_eq (by norm_num [eps]))
  have hγ (i : Fin d) : ∃ m : ℤ, canonical γ (x-y) i - v (i.natAdd r) = m := by
    simpa only [Fin.append_right] using hv (i.natAdd r)
  have heq := hs x (he hx) y (he hy) (fun i =>
    close_char (γ i) (hγ i) (hv' _) (by omega))
  obtain ⟨hb,hg⟩ := hcuts x hx y hy
  funext i
  rw [Pi.sub_apply]
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    have he' := congrFun heq i
    rw [Pi.sub_apply,Pi.sub_apply] at he'
    have hz : ∃ m : ℤ, canonical β (x-y) i - v (i.castAdd d) = m := by
      obtain ⟨m,hm⟩ := hv (i.castAdd d)
      simp only [Fin.append_left] at hm
      obtain ⟨j,hj⟩ := hβ i (x-y)
      exact ⟨m-j,by push_cast; linarith⟩
    have ha := exact_lift hb i (hv'' _) hz
    linarith only [ha,he']
  | right i =>
    simp only [Fin.append_right]
    exact exact_lift hg i (hv'' _) (hγ i)

end Priority

theorem stable_grid : StablePredict := by
  intro A hA
  obtain ⟨b,θ,hp⟩ := Priority.predict A hA
  let C := A + 3*b + 5
  refine ⟨C,by unfold C; omega,fun n hn => ⟨θ n + 1,?_⟩⟩
  intro p r _ hlarge Y hY
  choose β hβ using hY.character
  have hc : ∀ i x, ∃ m : ℤ, Y x i = Priority.canonical β x i + m := hβ
  obtain ⟨d,hd,γ,ν,hν⟩ := hp hn hlarge hY β hc
  have hbudget : 2*(b*n)+5+r+d ≤ C*n := by
    unfold C
    rw [add_mul,add_mul,mul_assoc]
    have := hY.size
    omega
  have hnum : A*n+d ≤ C*n := by
    unfold C
    rw [add_mul,add_mul,mul_assoc]
    omega
  refine ⟨d,fun x => Fin.append (Y x) (Priority.canonical γ x),
    Priority.enlarge hY γ hnum,Priority.stable hc hν hbudget,?_⟩
  intro x i
  simp only [Fin.append_left]

#print axioms Priority.stable
#print axioms stable_grid
end Cyclic.Orders.NearFour
end
