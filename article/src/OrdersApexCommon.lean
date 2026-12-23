import OrdersApexCommonRows
import OrdersApexCarry

/-! Subtract the common primitive on the cover. Every valid base
cube gives the required lower-list identity on every lift, so the
probability estimate is exactly the one from the face calculation. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Propagate
open scoped Classical BigOperators
set_option autoImplicit false

namespace CoverCarry
variable {H K : Type} [AddCommGroup H] [AddCommGroup K] {k e L r : ℕ}

lemma subtract {ρ : K →+ H} {g : H → ℝ} {Z : K → ℝ} {J : Finset (H → ℝ)}
    (x : Params k K) (u : ℝ)
    (h : N e L J (points (mapCube ρ x))
      ((alt (fun t => g (slot t (mapCube ρ x))) - u) +
        (u - alt (fun t => Z (slot t x))))) :
    Good e L (pull ρ J) (g ∘ ρ - Z) x := by
  have he : alt (fun t => (g ∘ ρ - Z) (slot t x)) =
      alt (fun t => g (slot t (mapCube ρ x))) - alt (fun t => Z (slot t x)) := by
    simp only [Pi.sub_apply,Function.comp_apply,map_slot,alt,smul_sub,sum_sub_distrib]
  rw [sub_add_sub_cancel] at h
  unfold Good
  rw [he]
  exact pull_n ρ x h

theorem assemble (e k a b : ℕ) (h : a ≤ a*(k-1))
    (hf : CommonFaces e k a b) (hc : Carry k e a b) : CommonCover e k a b h := by
  obtain ⟨A,hA,Hf⟩ := hf
  obtain ⟨B,hB,Hc⟩ := hc
  obtain ⟨D,hD,Ha⟩ := absorb (e-1) k
  let C := A*B*D
  have hAC : A ≤ C :=
    (Nat.le_mul_of_pos_right A hB).trans (Nat.le_mul_of_pos_right _ hD)
  refine ⟨C,hA.trans hAC,?_⟩
  intro L hL
  let M := L^A
  let R := M^B
  have hM : 2 ≤ M := hL.trans (le_pow hA)
  have hMR : M ≤ R := le_pow hB
  have hR : 2 ≤ R := hM.trans hMR
  have hpow : L^C = R^D := by
    unfold C R M
    rw [pow_mul L (A*B) D,pow_mul L A B]
  obtain ⟨P,hP⟩ := Hf L hL
  obtain ⟨Q,hQ⟩ := Hc M hM
  refine ⟨max P Q,?_⟩
  intro p _ hp η hη hsmall U hU g hg
  have hη' := (eps_pos L).le.trans hη
  have herr : (A:ℝ)*η ≤ C*η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAC) hη'
  obtain ⟨m,F,v,w,hdata,E,hE,hbad⟩ := hP (le_of_max_le_left hp) hη
    (herr.trans hsmall) hU g hg
  let ρ := project p b h
  obtain ⟨Z,hZ,r,hr,T,hT,hrows⟩ := hQ (le_of_max_le_right hp) ρ (project_cast h)
    hdata.1 F v (fun j => (hdata.2 j).1) (fun j => (hdata.2 j).2.1)
  obtain ⟨J,hJ,hsum⟩ := Ha hR hr hT (hE.mono hMR)
  rw [hpow]
  refine ⟨Z,hZ.mono (le_pow hD),pull ρ J,pull_dict ρ hJ,?_⟩
  rw [← map_pr ρ (project_onto p b h)] at hbad
  refine le_trans (Cube.pr_mono ?_) (hbad.trans herr)
  intro x hnot hgood
  let c := mapCube ρ x
  apply hnot
  apply subtract (ρ := ρ) x (topValue F w c)
  apply hsum c (hgood.2.mono hMR)
  exact hrows x c (map_slot ρ x) (fun j => w j c)
    (fun j t => (hdata.2 j).2.2 c t) hgood.1

end CoverCarry

theorem common_cover (e k a b : ℕ) (he : 1 ≤ e) (hek : e+1 < k) (h : a ≤ a*(k-1))
    (hf : CommonFaces e k a b) : CommonCover e k a b h :=
  CoverCarry.assemble e k a b h hf (Carry.aggregate he hek a b)

#print CommonCover
#print axioms CoverCarry.subtract
#print axioms CoverCarry.assemble
#print axioms common_cover
end Cyclic.Orders.Agreement
end
