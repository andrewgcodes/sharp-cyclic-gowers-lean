import OrdersBracketFlagRescale

/-! Eliminate the nonbase Hamming layers by differencing along their
invariant directions. The parity twist on the base converts the cube
with the unshifted-positive convention to the forward derivative. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

def base (r : ℕ) (f : ZMod p → ℂ) : ZMod p → ℂ := fun x => twist r (f x)

lemma base_bound {f : ZMod p → ℂ} (hf : Bdd f) : Bdd (base r f) :=
  fun x => (norm_twist _ _).le.trans (hf x)

lemma base_cube (f : ZMod p → ℂ) (h : X p r) (x : ZMod p) :
    cube (fun _ => base r f) h x = der f h x := by
  unfold cube der corner
  apply prod_congr rfl
  intro w _
  have hw : w.card ≤ r := by simpa using card_le_univ w
  simp only [base,twist]
  split_ifs <;> first | rfl | exact Complex.conj_conj _ | omega

lemma base_box [NeZero p] (f : ZMod p → ℂ) (h : X p r) :
    box (base r f) h = avg f h := by simp only [avg,box,base_cube]

def layer (a : X p r) (f : ZMod p → ℂ) (k : ℕ) (z : ZMod p × ZMod p) : ℂ :=
  ∏ w : Word r with w.card = k, twist (r-k) (f (vertex a (z.1 + k*z.2) w))

def line (a : X p r) (g : X p r → ℂ) (t : ZMod p) := g (fun i => a i + t)

lemma layer_bound (a : X p r) {f : ZMod p → ℂ} (hf : Bdd f) (k : ℕ) (z : ZMod p × ZMod p) :
    ‖layer a f k z‖ ≤ 1 := by
  rw [layer,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => (norm_twist _ _).le.trans (hf _)

lemma layer_zero (a : X p r) (f : ZMod p → ℂ) (z : ZMod p × ZMod p) :
    layer a f 0 z = base r f z.1 := by
  have he : (univ.filter fun w : Word r => w.card = 0) = {∅} := by ext; simp
  rw [layer,he,prod_singleton]
  simp [base]

lemma layer_prod (a : X p r) (f : ZMod p → ℂ) (z : ZMod p × ZMod p) :
    der f (fun i => a i + z.2) z.1 =
      base r f z.1 * ∏ i : Fin r, layer a f (i.val+1) z := by
  have hw (w : Word r) (_ : w ∈ univ) : w.card ∈ range (r+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ w))
  have hs (w : Word r) : vertex (fun i => a i + z.2) z.1 w =
      vertex a (z.1 + w.card*z.2) w := by
    simp only [vertex,sum_add_distrib,sum_const,nsmul_eq_mul]
    abel
  calc
    _ = ∏ k ∈ range (r+1), layer a f k z := by
      unfold der corner
      rw [← prod_fiberwise_of_maps_to (g := Finset.card) hw]
      refine prod_congr rfl fun k _ => prod_congr rfl fun w h => ?_
      rw [hs, (mem_filter.mp h).2]
    _ = _ := by
      rw [← Fin.prod_univ_eq_prod_range (fun k => layer a f k z),Fin.prod_univ_succ]
      rw [Fin.val_zero,layer_zero]
      rfl

variable [Fact (Nat.Prime p)]

lemma layer_invariant (hp : r < p) (a : X p r) (f : ZMod p → ℂ) (i : Fin r)
    (z : ZMod p × ZMod p) (u : ZMod p) :
    layer a f (i.val+1) (z + along (Gowers.slope i) u) = layer a f (i.val+1) z := by
  have he : (z + along (Gowers.slope i) u).1 + ↑(i.val+1) * (z + along (Gowers.slope i) u).2 =
      z.1 + ↑(i.val+1)*z.2 := by
    change z.1 + u + (↑(i.val+1) : ZMod p) * (z.2 + Gowers.slope i * u) = _
    rw [mul_add,← mul_assoc,Gowers.slope,mul_neg,mul_inv_cancel₀ (index_ne hp i)]
    ring
  unfold layer
  rw [he]

lemma along_cube (c : X p r) (f g : ZMod p → ℂ) (h : X p r) (z : ZMod p × ZMod p) :
    cube (fun _ y => f y.1 * g y.2) (fun i => along (c i) (h i)) z =
    cube (fun _ => f) h z.1 * cube (fun _ => g) (fun i => c i * h i) z.2 := by
  simp only [cube,twist_mul,prod_mul_distrib]
  simp [vertex,Prod.fst_sum,Prod.snd_sum,along]

lemma along_mean (hr : 0 < r) (c : X p r) (f g : ZMod p → ℂ) :
    ‖𝔼 h : X p r, 𝔼 z : ZMod p × ZMod p,
      cube (fun _ y => f y.1 * g y.2) (fun i => along (c i) (h i)) z‖ =
      joint c f g := by
  rw [← joint_norm hr]
  simp only [expect_prod,along_cube,box,Fintype.expect_mul_expect]

theorem start (hr : 0 < r) (hp : r < p) {f : ZMod p → ℂ} (hf : Bdd f)
    (g : X p r → ℂ) (a : X p r) :
    ‖𝔼 y, avg f (fun i => a i + y) * line a g y‖ ^ (2^r) ≤
      joint (r := r) Gowers.slope (base r f) (line a g) := by
  let F := fun z : ZMod p × ZMod p => base r f z.1 * line a g z.2
  let G := fun (i : Fin r) (z : ZMod p × ZMod p) => layer a f (i.val+1) z
  have hG (i : Fin r) (z : ZMod p × ZMod p) : ‖G i z‖ ≤ 1 :=
    layer_bound a hf (i.val+1) z
  have hI (i : Fin r) (z : ZMod p × ZMod p) (u : ZMod p) :
      G i (z + along (Gowers.slope i) u) = G i z := layer_invariant hp a f i z u
  have h := Gowers.directions (A := ZMod p) (V := ZMod p × ZMod p) (d := r)
    (fun i : Fin r => Gowers.along (Gowers.slope i : ZMod p)) F G hG hI
  have he : (𝔼 z, F z * ∏ i, G i z) = 𝔼 y, avg f (fun i => a i + y) * line a g y := by
    rw [expect_prod,expect_comm]
    refine expect_congr rfl fun y _ => ?_
    rw [avg,expect_mul]
    refine expect_congr rfl fun x _ => ?_
    rw [show der f (fun i => a i + y) x = _ from layer_prod a f (x,y)]
    unfold F G
    ring
  rw [he] at h
  unfold F at h
  rw [along_mean hr] at h
  exact h

#print axioms base_cube
#print axioms along_mean
#print axioms start
end Diag
end Cyclic.Orders.Flag
end
