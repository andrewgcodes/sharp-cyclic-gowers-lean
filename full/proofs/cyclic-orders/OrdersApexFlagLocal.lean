import OrdersApexFlagRound
import OrdersDescentFlag
import OrdersOrderedNearFour

/-! Keep all edge corrections on the same projected lifts. The affine
difference is an exact identity on the entire ambient space. The skew
error estimate is only used to locate the Fourier remainder. -/
noncomputable section
namespace Cyclic.Orders.Flag.Assembly
open NearFour Gowers
open NearFour.Exact (Bohr Kernel InBox edge smallActive)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem local_graph {p m d n M r a b N R k q e : ℕ} [NeZero p]
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}
    {T : Tensor r m} {s : X p r} {E E' : X p r → Prop} {ξ : X p r → ZMod p}
    {f : ZMod p → ℂ} {σ ρ δ : ℝ} {V : Fin e → ZMod p} {w : ZMod p → ℝ}
    (prim : PrimitiveStatement r) (pack : Packet a f γ χ Z T s E ξ)
    (P : Projected n M γ χ Z σ) (hsub : ∀ h, E' h → E h)
    (hpop : eps b ≤ Cube.pr E')
    (hc : ∀ h, E' h → ∀ l, smallActive γ χ ρ l →
      Controls T q δ (smallActive γ χ σ) l (fun i => edge Z (s i) (h i)))
    (hd : 0 ≤ δ) (hM : 1 ≤ M) (he : cost r M δ ≤ 1/200)
    (ha : a+8 ≤ N) (hn : n+n+8 ≤ N) (hNk : N ≤ k) (hb : b ≤ k)
    (hw : Kernel V R k w) (hR : 5 ≤ R)
    (hdiv : Divided γ χ r N q ρ (Bohr V (eps R))) :
    ∃ (y : X p r → Fin r → Vec P.k) (F : Form r P.k) (L : X p r → Vec P.k →ₗ[ℝ] ℝ),
      Ordinary k P.freq P.lift y F L E' ∧
      ∀ h, E' h → eps k ≤ ‖hat (der f h) (ξ h)‖ ∧
        InBox V k (ξ h - rounded P.freq (L h)) := by
  let y : X p r → Fin r → Vec P.k := fun h i => P.lift (h i) + P.corr (s i) (h i)
  obtain ⟨F,H⟩ := prim T pack.symm P.vis P.act
  choose c L hdiff hformula using fun h => H (y h)
  have hnk : n ≤ k := by omega
  refine ⟨y,F,L,?_,?_⟩
  · refine ⟨P.lifts.mono hnk,P.char,?_,?_,?_,(eps_le hb).trans hpop,fun h _ => ⟨c h,hdiff h⟩⟩
    · intro h i
      dsimp only [y]
      rw [add_sub_cancel_left]
      exact P.integer _ _
    · intro h i
      dsimp only [y]
      rw [add_sub_cancel_left]
      exact (P.bound _ _).trans (pow_le_pow_right₀ (by norm_num) hnk)
    exact (P.slot_card s).trans (Nat.pow_le_pow_right (by decide) hnk)
  intro h hh
  refine ⟨(eps_le (show a ≤ k by omega)).trans (pack.heavy h (hsub h hh)),?_⟩
  refine rounded_in_box P _ _ (pack.tracks h (hsub h hh)) ha hn hw hR ?_
  intro t ht
  obtain ⟨hγ,hχ,l,hl,hscale⟩ := hdiv t ht
  refine ⟨hγ,hχ,?_⟩
  have hle := eps_le (show n ≤ N by omega)
  obtain ⟨u₁,u₂,_⟩ := P.shift t (hγ.mono hle) (hχ.mono hle)
  have hvis : P.vis ∘ y h = fun i => edge Z (s i) (h i) := funext fun i => P.edge_vis _ _
  have htest := hc h hh l hl
  rw [← hvis] at htest
  have herr := (error (p := P.act ∘ y h) hd hM (fun i => P.blocks (s i) (h i)) htest).mono he
  rw [← hscale] at herr
  rw [← hvis,hformula h _ _ u₁ u₂,sub_sub_cancel]
  exact herr

#print axioms local_graph
end Cyclic.Orders.Flag.Assembly
end
