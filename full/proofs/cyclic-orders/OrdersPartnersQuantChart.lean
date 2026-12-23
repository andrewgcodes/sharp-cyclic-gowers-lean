import OrdersPartnersQuantCube
import ShortSampleOrbit

noncomputable section
namespace Cyclic.Orders.Nil.Sampling
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


variable {d B : ℕ} (G : Model d) (q : ℕ)

def bits (k q B : ℕ) := (q+1)*k+B+q*k+q

lemma combine (R D : ℝ) :
    ((2:ℝ)^(q+1))^G.step * (2^B*(2^q*R)^G.step*(2^q*D)) =
      2^(bits G.step q B)*R^G.step*D := by
  simp only [bits,pow_add,pow_mul,mul_pow]
  ring

theorem chart_bound (h : G.ChartBound ((2:ℝ)^B)) :
    (cubeModel G q).ChartBound ((2:ℝ)^(bits G.step q B)) := by
  have hq : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hdec (x y : Vec (dim G q)) (t : Vertex q) :
      ‖decode G q x t - decode G q y t‖ ≤ (2:ℝ)^q * ‖x-y‖ := by
    rw [← decode_sub]
    exact decode_bound G q _ _
  refine ⟨one_le_pow₀ (by norm_num),?_,?_⟩
  · intro R hR x y x' y' hx hy hx' hy'
    have hp := zero_le_one.trans hR
    have hm z (hz : ‖z‖ ≤ R) t : ‖decode G q z t‖ ≤ (2:ℝ)^q * R :=
      (decode_bound G q z t).trans (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [cubeModel_step,← combine G q]
    apply reverse_bound G q (by positivity)
    intro t
    rw [decode_sub]
    have h_mul (u v : Vec (dim G q)) : decode G q ((cubeModel G q).mul u v) t =
        G.mul (decode G q u t) (decode G q v t) := (ev G q t).mul u v
    rw [h_mul,h_mul]
    refine (h.mul _ (one_le_mul_of_one_le_of_one_le hq hR) _ _ _ _ (hm x hx t) (hm y hy t)
      (hm x' hx' t) (hm y' hy' t)).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^q)]
    exact mul_le_mul_of_nonneg_left (max_le_max (hdec _ _ _) (hdec _ _ _)) (by positivity)
  · intro R hR x y hx hy
    have hp := zero_le_one.trans hR
    rw [cubeModel_step,← combine G q]
    apply reverse_bound G q (by positivity)
    intro t
    rw [decode_sub]
    have h_inv (z : Vec (dim G q)) :
        decode G q ((cubeModel G q).inv z) t = G.inv (decode G q z t) := (ev G q t).inv z
    rw [h_inv,h_inv]
    refine (h.inv _ (one_le_mul_of_one_le_of_one_le hq hR) _ _
      ((decode_bound G q x t).trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      ((decode_bound G q y t).trans (mul_le_mul_of_nonneg_left hy (by positivity)))).trans ?_
    exact mul_le_mul_of_nonneg_left (hdec _ _ _) (by positivity)
#print axioms chart_bound

open Cyclic.Coord.Sampling (merge restrict_left restrict_right joint_affine)
variable {a : ℕ} {q} {H K : Type} [AddCommGroup H] [AddCommGroup K]
lemma joint_cube {G : Model d} {c : Vertex (a+q) → Vec d} (h : G.Cube c) :
    (cubeModel G q).Cube (fun s : Vertex a => encode G q (fun t => c (merge s t))) := by
  rw [Model.cube_iff]
  refine all_keys G q ?_
  intro i v
  change BoolPoly (wt G q (key G q i v)) _
  simp only [encode_key,wt_key]
  apply coeff_poly
  intro t
  exact restrict_left (h.boolPoly i) t

theorem sample_orbit {G : Model d} {g : K → Vec d} (hg : G.Polynomial g)
    (b : K) (L : H →+ K) (v : Fin q → K) :
    ∃ P : H → Vec (dim G q), (cubeModel G q).Polynomial P ∧
      ∀ x t, G.EquivMod (decode G q (P x) t) (g (affine (b + L x) v t)) := by
  choose c hc he using fun x => hg q (b + L x) v
  refine ⟨fun x => encode G q (c x),?_,?_⟩
  · intro a x h
    obtain ⟨u,hu,heq⟩ := hg (a+q) (b+L x) (Fin.append (fun i => L (h i)) v)
    refine ⟨_,joint_cube hu,fun s => (equiv_iff _ _ _ _).mpr ?_⟩
    intro t
    have ht : G.Cube (fun t => u (merge s t)) :=
      (G.cube_iff _).mpr fun i => restrict_right (hu.boolPoly i) s
    rw [decode_encode G q ht,decode_encode G q (hc _)]
    have hu' := heq (merge s t)
    dsimp only at hu'
    rw [joint_affine b L x h v s t] at hu'
    exact hu'.trans (he _ t).symm
  · intro x t
    dsimp only
    rw [decode_encode G q (hc x)]
    exact he x t

#print axioms joint_cube
#print axioms sample_orbit

end Cyclic.Orders.Nil.Sampling
end
