import OrdersDropMetricLastBridge

/-! The ordinary chain follows by replacing the last variable on every
prefix, using one common alphabet, and expanding the resulting list back
to entries of the original table and original box. -/

noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n t d e L l : ℕ} {S : H → Prop} {f : H → V} {B : Balls V}
  {P : Fin e → V} {A : Finset V}
variable {m c : ℕ} {F : Row (m+1) H V}

def tagCost (m c : ℕ) := outer m+c*outer m

lemma applyTable (h : TableAt m 0 c) (hn : 2 ≤ n) (hl : n ≤ L) (he : e ≤ L)
    (hB : Short.Lift.Stable B) (hs : symbols (fun _ => True) F ≤ 2^L)
    (hf : chain (combined B t L P) (m+1) n F) :
    let K := out (stage m L) c
    ∃ (a : ℕ) (U : Fin a → V) (g : Row (m+1) H V), a ≤ K^5 ∧
      (∀ i, source (fun _ => True) F P (U i)) ∧ D (m+1) (tagCost m c*n) g ∧
      ∀ z, Thick B (K^5*t) (RBox (K^5) U) (F z - g z) := by
  obtain ⟨A,hA,hx,hp,ha⟩ := sources hs he P
  obtain ⟨G,D,hn',hl',hD,hG,hP,hd,hT,hE⟩ := bridge hn hl he hB hA hp hx hf
  let b := stage m L
  let K := out b c
  have hk : K = b + b^c + 1 + (b^c*(b+b^c+1)+b^c) + (b^c+1)*b := rfl
  have hb : 2 ≤ b := hn.trans (hl.trans hl')
  have hk' : 2 ≤ K := by omega
  have ho : 2 ≤ outer m*n := hn.trans (Nat.le_mul_of_pos_left _ (outer_ge m))
  obtain ⟨r,W,hr,hw,hg⟩ := h ho hn' (he.trans hl') B hB D G P hD hG hP hT
  have hr' : r ≤ b^c := hr
  have he' : e ≤ b := he.trans hl'
  have hus : ∀ i, Uses K A (Fin.append P W i) := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Uses.of_mem (by omega) (hp i)
    | right i =>
      rw [Fin.append_right]
      have huse : Uses (b^c*(b+b^c+1)+b^c) A (W i) := (hw i).bind hd
      exact huse.mono (by omega)
  have hjoin := hE.add hg (fun _ _ => thick_pair)
  rw [sub_add_cancel] at hjoin
  have hbump : b*t + b^c*(b*t) ≤ K*t := by
    rw [←mul_assoc,←add_mul]
    exact Nat.mul_le_mul_right _ (by rw [add_mul (b^c),one_mul] at hk; omega)
  have hsmall : Err m 0 (tagCost m c*n) (Thick B (K*t) (RBox K (Fin.append P W))) (snocTable F) :=
    hjoin.mono (by unfold tagCost; rw [add_mul,mul_assoc])
      (fun _ h => h.mono hbump (fun _ h => h.mono (show b+b^c+1 ≤ K by omega)))
  obtain ⟨g,hg',hh⟩ := snocErr hsmall
  obtain ⟨a,U,ha',hu,hu'⟩ := recover (A:=A) ⟨_,hx 0⟩ ha hk' (by omega : e+r ≤ K) hus hh
  exact ⟨a,U,g,ha',hu,hg',fun z =>
    (hu' z).mono (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)) (fun _ h => h)⟩

end Cyclic.Orders.Drop.Metric.Last

namespace Cyclic.Orders.Drop.Metric
open Coefficients Last
set_option autoImplicit false

theorem last (m : ℕ) (h : TableReturn m 0) : ChainReturn (m+1) := by
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨b,hb⟩ := out_growth m c
  let C := b + tagCost m c + 1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L d t hn hl hd H V _ _ _ _ B hB F P hs hf
  have hu : (out (stage m L) c)^5 ≤ L^C :=
    (hb L (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  obtain ⟨a,U,g,ha,hs',hg,hg'⟩ := applyTable hc hn hl hd hB hs hf
  exact ⟨a,U,g,ha.trans hu,hs',hg.mono (Nat.mul_le_mul_right _ (by unfold C; omega)),
    fun z => (hg' z).mono (Nat.mul_le_mul_right _ hu) (fun _ h => h.mono hu)⟩

#print axioms last
end Cyclic.Orders.Drop.Metric
end
