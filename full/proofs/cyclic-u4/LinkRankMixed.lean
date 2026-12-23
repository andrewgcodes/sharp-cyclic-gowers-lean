import LinkRankGraph
import ShortRankPartition
import PartnersRankDefs

/-! Section 8.4. Recover the original error list plus a linear number
of new generators, with loss charged to the density parameter alone. -/
noncomputable section
namespace Cyclic.RankGraph
open Finset Counting Cube Denom.Exact Matrix
open scoped Pointwise Classical
set_option autoImplicit false

def cost (c : ℕ) := (c+5)*35+2+(121*c+1)

lemma input_bound {n : ℕ} (hn : 2 ≤ n) (c : ℕ) : 5*n^c+4 ≤ n^(c+5) := by
  have h1 : 1 ≤ n^c := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  have h := Nat.mul_le_mul_left (n^c) (Nat.pow_le_pow_left hn 5)
  omega

lemma output_bound {n : ℕ} (hn : 2 ≤ n) (c : ℕ) :
    n^c + (n^(c+5))^35 + 1 ≤ n^cost c := by
  rw [← pow_mul]
  have ha := Nat.pow_le_pow_right (by omega : 0 < n) (show c ≤ (c+5)*35 by omega)
  have hb : 1 ≤ n^c := Nat.one_le_pow _ _ (by omega)
  apply le_trans _ (Nat.pow_le_pow_right (by omega)
    (show (c+5)*35+2 ≤ cost c by unfold cost; omega))
  rw [pow_add]
  have h := Nat.mul_le_mul_left (n^((c+5)*35)) (Nat.pow_le_pow_left hn 2)
  omega

lemma graph_restrict {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    {T : Finset (H × (Fin d → ℤ))} {S : H → Prop} {w : H → Fin d → ℤ}
    (hT : T ⊆ graph S w) :
    len T ≤ num (fun x => (x,w x) ∈ T) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    refine @Finset.mem_filter _ _ (fun a => Classical.propDecidable ((a,w a) ∈ T)) _ _ |>.mpr ?_
    exact ⟨mem_univ _,by rw [(graph_mem (hT hu)).2];exact hu⟩
  · intro u hu v hv he
    exact Prod.ext he (((graph_mem (hT hu)).2.symm.trans (congrArg w he)).trans
      (graph_mem (hT hv)).2)

theorem mixed (hpfr : Coord.Rank.WeakPFR) : Partners.Rank.Mixed := by
  intro a
  obtain ⟨c,hc⟩ := Short.mixed_partition a
  refine ⟨cost c,?_⟩
  intro H V _ _ _ _ n L b k K hn hL hLn hK hbits hb hk A f g j E P hf he h
  obtain ⟨S,r,Z,z,α,_,φ,hSA,hs,hr,hα,hz,hsz,hφ⟩ :=
    hc hn hL hLn hK hbits hb hk A f g j E P hf he h
  let N := n^(c+5)
  have hN : 5*n^c+4 ≤ N := input_bound hn c
  have hn' : n ≤ N := Nat.le_self_pow (by omega) _
  obtain ⟨ι,D,p,hD,hp⟩ := projection hN P Z f z S φ hz hsz hφ
  let w := fun x => p.proj *ᵥ z x
  have hcard : len (graph S w) = num S := graph_len S w
  have hKp : 0 < K := by linarith
  have hne : (graph S w).Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((div_pos (size_pos H) (pow_pos hKp _)).trans_le (hs.trans_eq hcard.symm))
  have small : len (graph S w - graph S w) ≤ K^c * len (graph S w) :=
    (graph_bound S w φ hp).trans (by rw [hcard];exact hα)
  obtain ⟨T,hT,ht,htr⟩ := Coord.Rank.thin hpfr c (graph S w) hne hL hK hbits small
  let u := fun x : ↥T => z x.val.1
  have hu (x : ↥T) (i) : (u x i).natAbs ≤ 2^N :=
    (hz x.val.1 i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m,hm,W,hW⟩ := Short.mixed_recovery (hn.trans hn') (hr.trans (by omega))
    (hk.trans hn') P Z D u p.entries hD hu p
  have hw : (fun x : ↥T => Short.rat (p.proj *ᵥ u x)) =
      (fun x : ↥T => Short.rat x.val.2) := funext fun x =>
    congrArg Short.rat (graph_mem (hT x.property)).2
  rw [hw] at hm
  refine ⟨fun x => (x,w x) ∈ T,m,W,fun x hx => hSA x (graph_mem (hT hx)).1,?_,?_,?_⟩
  · calc
      _ ≤ size H / K^(c+(120*c+1)) :=
        div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
          (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by unfold cost; omega))
      _ = size H / K^c / K^(120*c+1) := by rw [pow_add,div_div]
      _ ≤ len (graph S w) / K^(120*c+1) := div_le_div_of_nonneg_right
        (hs.trans_eq hcard.symm) (by positivity)
      _ ≤ _ := ht.trans (graph_restrict hT)
  · exact (hm.trans htr).trans (Nat.mul_le_mul_right _ (by unfold cost; omega))
  · intro x hx
    obtain ⟨v,t,hvt,hv,hT'⟩ := hW ⟨(x,w x),hx⟩
    change ev Z (z x) = v+t at hvt
    refine ⟨f x - ev Z (z x) + v,t,?_,?_,?_⟩
    · rw [add_assoc,← hvt,sub_add_cancel]
    · exact ((hsz x (graph_mem (hT hx)).1).add hv).mono (output_bound hn c)
    · exact hT'.mono ((show N^35 ≤ n^c + N^35 + 1 by omega).trans (output_bound hn c))

#print axioms mixed
end Cyclic.RankGraph
