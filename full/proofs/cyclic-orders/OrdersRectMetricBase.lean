import OrdersRectMetricTuple

/-! Base of the split induction. A single application of the ordered
chain assertion to a tuple of actual rows suffices at prefix length
zero. Neither the tag exponent nor the chain exponent depends on the
number of rows selected. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Denom.Exact Coefficients Ordered Short Finset
open scoped Classical
set_option autoImplicit false

namespace Tuple
variable {V H : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H]
  {k d n L t r K : ℕ} {C : Balls V} {P : Fin d → V}

omit [AddCommGroup H] in
lemma evaluate {F : Tab 0 r H V} (hC : Lift.Stable C) (hK : 2 ≤ K) (hk : k ≤ K)
    (u : Fin k → H) (w : H → Q k) (hw : ∀ x, SmallVec (2^K) (w x))
    (hr : ∀ x, F Fin.elim0 x = ∑ i, w x i • F Fin.elim0 (u i))
    (U : Fin d → Fin k → V) {g : Row r H (Fin k → V)} (hg : D r n g)
    (h : ∀ z, Thick (pointBalls (Fin k) C) (L*t) (RBox L U)
      ((fun i => F Fin.elim0 (u i) z) - g z)) (hl : L ≤ K) :
    Err 0 r n (Near C t (K^5) (flatten U)) F := by
  refine ⟨_,err_of_tuple (hg.map (combine w)),fun p x z => ?_⟩
  have he (i : Fin k) : Near C t K (flatten U) (F Fin.elim0 (u i) z - g z i) :=
    Near.mono (unpack_one (h z) i) hl
  rw [Subsingleton.elim p Fin.elim0,combine_apply,hr x,Finset.sum_apply]
  simp only [Pi.smul_apply,←sum_sub_distrib,←smul_sub]
  exact Near.combo hC hK hk (hw x) he

def cost (a L : ℕ) := L^6 + width L ^ a
lemma growth (a : ℕ) : Growth (fun L => (cost a L)^5) := by
  have hw : Growth width :=
    ((Growth.base.add (Growth.const 1)).mul Growth.base).add Growth.base
  exact ((Growth.base.pow 6).add (hw.pow a)).pow 5

end Tuple

theorem base (r : ℕ) (h : Coefficients.ChainReturn r) : Coefficients.TableReturn 0 r := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb⟩ := Tuple.growth a
  let c := a+b
  refine ⟨c,ha.trans (Nat.le_add_right _ _),?_⟩
  intro n L t d hn hL hd H V _ _ _ _ C hC A F P hA hF hP hT
  have hp := hn.trans hL
  obtain ⟨⟨j,hj,Y,M,_,hy,he⟩,hchain⟩ := table_zero.mp hT
  obtain ⟨k,hk,u,_,_,hs⟩ := short_basis_bits Y hp hj hy
  choose w hw hr using fun x => hs (Y x) (Submodule.subset_span ⟨x,rfl⟩) (hy x)
  have hr' (x : H) : F Fin.elim0 x = ∑ i, w x i • F Fin.elim0 (u i) := by
    have h' := congrArg M (hr x)
    simp only [map_sum,map_smul,←he] at h'
    exact h'.symm
  let G : Row r H (Fin k → V) := fun z i => F Fin.elim0 (u i) z
  have hG (z i) : G z i ∈ A := hF _ _ _
  have hk' := hk.trans hj
  have hn' : n ≤ Tuple.width L := hL.trans (Nat.le_add_left _ _)
  have hd' : k*d ≤ Tuple.width L :=
    (Nat.mul_le_mul (hk'.trans (Nat.le_succ _)) hd).trans (Nat.le_add_right _ _)
  have hc := Tuple.packed_chain hn hk' u hchain
  obtain ⟨s,U,g,hs',hU,hg,hbox⟩ := h hn hn' hd' (pointBalls (Fin k) C)
    (Tuple.stable C hC) G (Tuple.pack k P) (Tuple.symbol_count hA hk' G hG) hc
  let K := Tuple.cost a L
  have h₁ : L^6 ≤ K := Nat.le_add_right _ _
  have h₂ : (Tuple.width L)^a ≤ K := Nat.le_add_left _ _
  have h₃ : L ≤ K := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h₁
  have h₄ : K^5 ≤ L^c := (hb _ hp).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  have h₅ : 2 ≤ K := hp.trans h₃
  have h₆ : 1 ≤ L^c := Nat.one_le_pow _ _ (by omega)
  have ht : s*k ≤ L^c :=
    (Nat.mul_le_mul (hs'.trans h₂) (hk'.trans h₃)).trans
      ((sq K).symm.le.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans h₄))
  have hnear := Tuple.evaluate (F := F) hC h₅ (hk'.trans h₃) u w
    (fun x => (hw x).bits_mono h₁) hr' U hg hbox h₂
  refine ⟨s*k,flatten U,ht,fun i => ?_,hnear.mono (Nat.mul_le_mul_right _
    (Nat.le_add_right _ _)) (fun _ he => Near.mono he h₄)⟩
  exact (Tuple.from_entry hP G hG (hU _) _).mono h₆

#print axioms base
end Cyclic.Orders.Rect.Metric
end
