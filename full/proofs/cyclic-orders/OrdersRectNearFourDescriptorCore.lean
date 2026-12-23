import OrdersRectNearFourDescriptorInput
import OrdersOrderedNearFourReal

/-! Frequency descriptors for one and two free parameters. In both
cases the gate sees a real representative of the actual selected
frequency. Only a restriction of its original domain is made. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers.Glue
open Sharp (eps)
set_option autoImplicit false

namespace Descriptor

def SingleCompiler : Prop :=
  ∀ (p : ℕ) {r : ℕ} (c : ℝ) (P : Vec r →ₗ[ℝ] ℝ),
    ∃ G : Gate r 0, ∀ z, G.α z 0 = (p:ℝ)*(c + P z)

def PairCompiler : Prop :=
  ∀ (p : ℕ) {r s d : ℕ} (U : Vec d) (P : BiAffine r s) (Q : Fin d → BiAffine r s),
    ∃ G : Gate (r+s) d, ∀ R : ℝ, 1 ≤ R → ∀ (z : Vec r) (y : Vec s) (e : Vec d),
      ‖z‖ ≤ R → ‖y‖ ≤ R → ‖e‖ ≤ R → (∀ i, ∃ a : ℤ, e i - (Q i).eval z y = a) →
      ∃ w, ‖w‖ ≤ Gate.cost (r+s) d R ∧ Nil.integral (w-G.J (Fin.append z y)) ∧
        G.α (Fin.append z y) w = (p:ℝ)*(P.eval z y + ∑ i, U i*e i)

theorem one_of_capture (b : ℕ) (hb : 1 ≤ b) (hg : GraphLifts) (hcompile : SingleCompiler)
    (hc : ∀ A, 1 ≤ A → Gate.CaptureTheorem b A) : DescriptorOne b (D b) := by
  intro A hA
  obtain ⟨a,ha,hlift⟩ := hg A hA
  obtain ⟨C,hC,hcap⟩ := hc a ha
  refine ⟨C,hC,fun t ht => ⟨0,?_⟩⟩
  intro p _ _ i S ξ hS hξ
  have hn : 2 ≤ t^b := ht.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨U,hU,hu,r,Z,P,c,hZ,he⟩ := hlift (t^b) hn S (fun x => ((ξ ![x]).val:ℝ)/p) hS hξ
  obtain ⟨G,hG⟩ := hcompile p c P
  refine hcap (d := 1) ht (dim_le hb ht hZ.size) (Nat.zero_le _) G i
    (fun x => S (x 0)) (fun x => U (x 0)) ξ _ (one_affine hZ) (fun _ h => hU _ h)
    (hu.trans_eq (one_mass U).symm) ?_
  intro x hx
  refine ⟨Z (x 0),0,by rw [sub_self]; exact Nil.integral_zero,fun j => Fin.elim0 j,
    vec_norm (by positivity) (hZ.bound _),by rw [norm_zero]; positivity,?_⟩
  have eq : ![x 0] = x := (Spectrum.vecOne p).apply_symm_apply x
  have h := he (x 0) hx
  rw [eq] at h
  exact (hG _).trans (normalized _ h)

theorem two_of_capture (b : ℕ) (hb : 1 ≤ b) (hp : Pairs b) (hcompile : PairCompiler)
    (hc : ∀ A, 1 ≤ A → Gate.CaptureTheorem b A) : DescriptorTwo b (D b) := by
  intro A hA
  obtain ⟨a,_,hpairs⟩ := hp A hA
  obtain ⟨C,hC,hcap⟩ := hc (charge a) (charge_pos a)
  refine ⟨C,hC,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := hpairs t ht
  refine ⟨R,?_⟩
  intro p _ hlarge i S ξ hS hξ
  obtain ⟨U,hU,hu,r,s,d,Z,Y,V,P,Q,hZ,hY,hd,hrep⟩ :=
    hR hlarge S (fun x y => ((ξ ![x,y]).val:ℝ)/p) hS hξ
  obtain ⟨G,hG⟩ := hcompile p V P Q
  have hv : r+s ≤ charge a*t^(b+1) := by
    have h := Nat.mul_le_mul_right (t^(b+1)) (by unfold charge; omega : a+a ≤ charge a)
    rw [add_mul] at h
    exact (Nat.add_le_add (dim_le hb ht hZ.size) (dim_le hb ht hY.size)).trans h
  have hh : d ≤ charge a*t^(b+1) := hd.trans (Nat.mul_le_mul_right _ (charge_le a))
  have he : eps (charge a*t^b) ≤ Cube.pr U :=
    (eps_le (Nat.mul_le_mul_right _ (charge_le a))).trans hu
  refine hcap (d := 2) ht hv hh G i (fun x => S (x 0,x 1)) (fun x => U (x 0,x 1))
    ξ _ (two_affine hZ hY) (fun _ h => hU _ h) (he.trans_eq (two_mass U).symm) ?_
  intro x hx
  obtain ⟨e,he,hi,heq⟩ := hrep (x 0) (x 1) hx
  let B := (2:ℝ)^(a*t^b)
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hz : ‖Z (x 0)‖ ≤ B := vec_norm (zero_le_one.trans hB) (hZ.bound _)
  have hy : ‖Y (x 1)‖ ≤ B := vec_norm (zero_le_one.trans hB) (hY.bound _)
  obtain ⟨w,hw,hint,hw'⟩ := hG B hB _ _ e hz hy (vec_norm (zero_le_one.trans hB) he) hi
  have hcost := cost_bound hb ht hZ.size hY.size hd
  refine ⟨Fin.append (Z (x 0)) (Y (x 1)),w,by rw [sub_self]; exact Nil.integral_zero,
    hint,(visible_norm _ _ hz hy).trans ((Gate.le_cost _ _ hB).trans hcost),hw.trans hcost,?_⟩
  have eq : ![x 0,x 1] = x := (Spectrum.vecTwo p).apply_symm_apply x
  dsimp only at heq
  rw [eq] at heq
  exact hw'.trans (normalized _ heq)

#print axioms one_of_capture
#print axioms two_of_capture
end Descriptor
end Cyclic.Orders.NearFour
end
