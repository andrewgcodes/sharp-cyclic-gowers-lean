import OrdersRectFlagMass
import OrdersPartnersFlag
import OrdersPromoteFlag

/-! Jensen acts in the auxiliary grid before the fractional correction
is removed. The fourth moment estimate is applied with the actual
linear tilt. No translate of a finite grid by a real vector is used. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps Z Grid)
open Control.Period (phase_norm)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p m M n k r : ℕ} [NeZero p] [NeZero M]

lemma jensen {I : Type} [Fintype I] [Nonempty I] (F : I → ZMod p → ℂ) (ν : ZMod p) :
    ‖hat (fun x => 𝔼 i, F i x) ν‖^4 ≤ 𝔼 i, ‖hat (F i) ν‖^4 := by
  have hh : hat (fun x => 𝔼 i, F i x) ν = 𝔼 i, hat (F i) ν := by
    simp only [hat,expect_mul]
    rw [expect_comm]
  rw [hh]
  exact (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 4).trans
    (expect_power (fun i => ‖hat (F i) ν‖) (fun _ => norm_nonneg _) (by decide))

def box (γ : Fin k → ZMod p) (n : ℕ) := univ.filter (InBox γ n)
lemma mem_box {γ : Fin k → ZMod p} {ξ : ZMod p} : ξ ∈ box γ n ↔ InBox γ n ξ := by
  simp [box]

lemma transfer {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (Q : Finset (ZMod p)) (F : I × J → ZMod p → ℂ) (G : I → ZMod p → ℂ)
    (h : ∀ i x, (𝔼 j, F (i,j) x) = G i x) :
    (𝔼 i, ∑ ν ∈ Q, ‖hat (G i) ν‖^4) ≤
      𝔼 z, ∑ ν ∈ Q, ‖hat (F z) ν‖^4 := by
  rw [← univ_product_univ,expect_product]
  apply expect_le_expect
  intro i _
  rw [expect_sum_comm]
  apply sum_le_sum
  intro ν _
  rw [←funext (h i)]
  exact jensen (fun j => F (i,j)) ν

variable {U : Fin m → ZMod p} {u : ZMod p → Z m} {γ : Fin k → ZMod p}
  {V : Finset (Z m)} {ρ : ZMod p → Z m → ℝ} {w : ZMod p → ℝ}
  {H : Finset (Z m)} {j : Word r → ZMod p → ℝ}
  {D : Word r → Z m} {h : X p r} {y : Fin r → Vec m} {Z₀ : ZMod p → Vec m}
  {P : Form r m} {L : Vec m →ₗ[ℝ] ℝ} {c : ℝ}

theorem corrected (hp : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (hu : ∀ x i, (u x i:ℝ) = Z₀ x i - centered U x i)
    (hd : D ∅ = 0) (ha : Aligned U j h y D) (hh : Hit n U Z₀ h y V ρ)
    (he : eps n ≤ Cube.pr (pass j h))
    (hD : ∀ a i, (D a i).natAbs ≤ 2^n) (hM : 4*2^n < M)
    (hi : Identity (fun x => P (fun _ => x)) y L c) :
    eps (9*(n+n*2^r)) ≤ 𝔼 b : Aux M m r,
      ∑ ν ∈ box γ n, ‖hat (fun x =>
        correction U L c D b.2 x * corner (masks U P j V ρ b) h x) ν‖^4 := by
  let F := fun (b : Aux M m r) x => correction U L c D b.2 x *
      corner (masks U P j V ρ b) h x
  let v := fun σ : Word r → V => (σ ∅).val
  have hm := array_mass hp hj hu hd ha hh he
  have hl : n ≤ n+n*2^r := Nat.le_add_right _ _
  have hreg : Regular (n+n*2^r) u :=
    (show (Cube.values (defect u)).card ≤ 2^n from hp.regular).trans
      (Nat.pow_le_pow_right (by decide) hl)
  have h₁ := digit_fourth (Q := box γ n) hreg hp.pos hp.mean
    (fun ξ hξ => mem_box.mpr (hp.fourier ξ hξ)) H
    (hp.small.trans (Nat.pow_le_pow_right (by decide) hl))
    ((eps_le hl).trans hp.frequent) v (fun σ => hp.bound _ (σ ∅).property)
    hM (array j V ρ D h) (array_nn hp hj) hm (tilt L)
  refine h₁.trans (transfer (box γ n) F _ ?_)
  intro θ x
  exact exact_mean (C := fun z => P (fun _ => z)) (v := fun i : V => i.val)
    (ρ := fun x i => ρ x i.val) ha hi (fun i => hp.bound _ i.property) hD hM θ x

def loss (r : ℕ) := 100*(9*(1+2^r))

theorem fourth (hn : 2 ≤ n) (hm : m ≤ n)
    (hp : Predictor n u γ V ρ w H) (hj : ∀ a, Patch U ((2:ℝ)^n) (j a))
    (hu : ∀ x i, (u x i:ℝ) = Z₀ x i - centered U x i)
    (hd : D ∅ = 0) (ha : Aligned U j h y D) (hh : Hit n U Z₀ h y V ρ)
    (he : eps n ≤ Cube.pr (pass j h))
    (hD : ∀ a i, (D a i).natAbs ≤ 2^n) (hM : 4*2^n < M)
    (hi : Identity (fun x => P (fun _ => x)) y L c) :
    eps (loss r*n) ≤ 𝔼 b : Aux M m r, ∑ ν ∈ box (Fin.append γ U) (loss r*n),
      ‖hat (corner (masks U P j V ρ b) h) (rounded U L + ν)‖^4 := by
  let l := 9*(n+n*2^r)
  have hl : n ≤ l := by unfold l; omega
  have eq : loss r*n = 100*l := by unfold loss l; ring
  let Γ := rounded U L
  let S := box (Fin.append γ U) (100*l)
  obtain ⟨z,hz⟩ := (hj ∅).localize
  have hf := fractional_fourth (hn.trans hl) (hm.trans hl) U z (slope L) Γ
    (box γ n) (S.image (fun x => Γ+x))
    (fun b : Aux M m r => corner (masks U P j V ρ b) h)
    (fun b => e (-c) * weight D b.2)
    (by intro i; rw [norm_mul,phase_norm,norm_weight,one_mul])
    (fun b => corner_bound hp hj P b h)
    (fun b x hx => hz x (base_support P b h x hx))
    (fun ν hν ξ hξ => mem_image.mpr ⟨ν+ξ,
      mem_box.mpr (box_append (box_mono (mem_box.mp hν) (by omega : n ≤ 100*l)) hξ),
      (add_assoc _ _ _).symm⟩)
    (corrected hp hj hu hd ha hh he hD hM hi)
  rw [eq]
  refine hf.trans_eq (expect_congr rfl fun b _ => ?_)
  rw [sum_image (by exact fun _ _ _ _ he => add_left_cancel he)]

#print axioms corrected
#print axioms fourth
end Cyclic.Orders.Flag.Coherence
end
