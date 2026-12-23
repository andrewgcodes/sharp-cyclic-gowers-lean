import DenomRankTools

/-! With sharp row and mixed estimates, the exact-cube step costs
O(L²) generators. Only the heights use the alphabet parameter n. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Rank
open Counting Cube Exact
open Partners.Rank (Mixed Individual RowCoverRank RowsRank)
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {a b c d e k L n r s C : ℕ} {K : ℝ}


def exactFactor (b c s : ℕ) := b+c+1+4*s
def exactLoss (a c s : ℕ) := (c*8+paletteLoss a s+1)*11
def mixedSize (b n : ℕ) := n+n^b+b*n^2
def preBits (a b c s n : ℕ) :=
  2+exactFactor b c s*n^2+((mixedSize b n)^c+(mixedSize b n)^c)+(n*scale a)^s

theorem exactGrowth (a b c s : ℕ) : Growth (fun n => (preBits a b c s n)^33) := by
  have h := Growth.base
  have hm : Growth (mixedSize b) :=
    (h.add (h.pow b)).add ((Growth.const b).mul (h.pow 2))
  have hf := (Growth.const (exactFactor b c s)).mul (h.pow 2)
  have ht := (h.mul (Growth.const (scale a))).pow s
  exact ((((Growth.const 2).add hf).add ((hm.pow c).add (hm.pow c))).add ht).pow 33

theorem rank_sum (s : ℕ) (hL : 1 ≤ L) (hd : d ≤ b*L^2) (hr : r ≤ c*L) :
    d+r+(1+paletteRank (s*L)) ≤ exactFactor b c s*L^2 := by
  have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) L
  have h₂ := Nat.mul_le_mul_left c h₁
  have h₃ := Nat.mul_le_mul_left s h₁
  unfold paletteRank exactFactor
  nlinarith only [hL,h₁,h₂,h₃,hd,hr]

theorem finish_exact [Module ℚ V] {f g : H → V} {A S : H → Prop} {P : Fin d → V}
    (hk : 2 ≤ K) (hn : L ≤ n) (hS : ∀ x, S x → A x ∧ g x = f x)
    (hr : ∀ x, S x → RBox ((mixedSize b n)^c+(mixedSize b n)^c) P (f x))
    (hd : d+(1+paletteRank (s*L)) ≤ exactFactor b c s*L^2)
    {E : Box H → Prop} {U : Fin (1+paletteRank (s*L)) → V}
    (he : 1/K^(c*8+paletteLoss a s) ≤ pr E)
    (hu : ∀ u, E u → internal S u ∧ IBox ((n*scale a)^s) U (delta g u)) :
    Result A f K (exactLoss a c s) (exactFactor b c s*L^2) ((preBits a b c s n)^33) := by
  have h₁ := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
  have h (u) (hE : E u) : internal A u ∧
      (∀ i, RBox ((mixedSize b n)^c+(mixedSize b n)^c) (Fin.append P U) (f (vertex i u))) ∧
      IBox ((n*scale a)^s) (Fin.append P U) (delta f u) := by
    obtain ⟨hi,hh⟩ := hu u hE
    have hh' : (fun i => g (vertex i u)) = (fun i => f (vertex i u)) :=
      funext fun i => (hS _ (hi i)).2
    rw [delta,hh'] at hh
    exact ⟨fun i => (hS _ (hi i)).1,fun i => (hr _ (hi i)).left U,IBox.right P hh⟩
  have h₂ : 2 ≤ preBits a b c s n := by unfold preBits; omega
  have h₃ : d+(1+paletteRank (s*L)) ≤ preBits a b c s n := by unfold preBits; omega
  have h₄ : (mixedSize b n)^c+(mixedSize b n)^c ≤ preBits a b c s n := by unfold preBits; omega
  have h₅ : (n*scale a)^s ≤ preBits a b c s n := by unfold preBits; omega
  exact (common hk he h h₂ h₃ h₄ h₅).mono hk le_rfl hd le_rfl

def ExactBound (C : ℕ) : Prop :=
  ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (A : H → Prop) (q : H → V) (n L : ℕ) (K : ℝ),
    2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L → Cyclic.symbols A q ≤ 2^n →
    size H^4/K ≤ cubeCount A q → Result A q K C (C*L^2) (n^C)

theorem exact_rank (mixed : Mixed) (ind : Individual) (rows : RowsRank) :
    ∃ C, ExactBound C := by
  obtain ⟨a,hier⟩ := H6.hierarchy
  obtain ⟨b,hrows⟩ := rows a
  obtain ⟨c,hmix⟩ := mixed (pairLoss a b)
  obtain ⟨s,hind⟩ := ind a
  obtain ⟨C,hC,hfac,hbits⟩ :=
    consolidate (exactLoss a c s) (exactFactor b c s) (exactGrowth a b c s)
  refine ⟨C,?_⟩
  intro H V _ _ _ _ A q n L K hn hL hLn hk hkl hsize he
  obtain ⟨f,hq,hf,hc⟩ := bounded_extension A q hk hsize he
  obtain ⟨g,B,P,D,T,ha,hp,hd,ht,hz,herr,_,hw,hb,hD,hB,hdef,hg,hrow,hpair⟩ :=
    hier H V A f K hk hc
  obtain ⟨d,hd',W,S,C',hs,hC',hw'⟩ := hrows H V n L K (values f) B P D hn hL hLn hk hkl
    hf hp hd hz herr hw hb hD hB hdef hpair
  obtain ⟨G,J,E,hE,hgood⟩ := select_pairs hk ha (fun _ hx => hx.2) hs hp hC' ht hrow hw'
  have hmn : n ≤ mixedSize b n := by unfold mixedSize; omega
  have hmb : n^b ≤ mixedSize b n := by unfold mixedSize; omega
  have hmd : d ≤ mixedSize b n := (hd'.trans (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left hLn 2))).trans (Nat.le_add_left _ _)
  obtain ⟨S₁,r,Z,hS,h₁,hr,hz'⟩ := hmix (hn.trans hmn) hL (hLn.trans hmn) hk hkl hmb hmd
    (fun x => A x ∧ g x = f x) f G J E W (hf.trans (pow_le_pow_right₀ (by norm_num) hmn)) hE hgood
  have hr' (x) (hx : S₁ x) :
      RBox ((mixedSize b n)^c+(mixedSize b n)^c) (Fin.append W Z) (f x) := by
    obtain ⟨v,w,hvw,hv,hw⟩ := hz' x hx
    rw [hvw]
    exact hv.append hw
  have hN : n ≤ n*scale a := Nat.le_mul_of_pos_right _ (by unfold scale; omega)
  have hm (p) (h : p ∈ P) : HasModel (s*L) ((n*scale a)^s) (K^s) p := by
    have hu := (len_mono (spoken_range (hw p h))).trans (vocab_bound _ hn hf a)
    have hδ : len (defects p) ≤ K^a := (len_mono (show defects p ⊆ D from
      fun _ hx => herr (mem_biUnion.mpr ⟨p,h,hx⟩))).trans hd
    obtain ⟨U,z,t,hz,ht,_,heq⟩ := hind (hn.trans hN) hL (hLn.trans hN) hk hkl p hδ hu
    exact ⟨U,values t,ht,fun x => ⟨t x,value_mem t x,z x,hz x,sub_eq_iff_eq_add.mpr (heq x)⟩⟩
  obtain ⟨E',U,he',hu⟩ := frozen hk h₁ hp hd hg hm
  have hout := finish_exact hk hLn hS hr' (rank_sum s hL hd' hr) he' hu
  exact (hout.mono hk hC (Nat.mul_le_mul_right _ hfac) (hbits n hn)).restrict
    (fun x hx => ⟨hx,hq x hx⟩)

#print axioms finish_exact
#print axioms exact_rank
end Cyclic.Denom.Rank
end
