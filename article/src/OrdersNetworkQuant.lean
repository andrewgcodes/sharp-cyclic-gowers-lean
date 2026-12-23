import OrdersNetworkQuantSlice

/-! The common orbit from sparse agreement, for every smaller arity
and every frozen tuple of dummy variables. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
set_option autoImplicit false

theorem descriptors (r : ℕ) (_hr : 1 ≤ r) (ha : Agreement r) : Descriptors r := by
  obtain ⟨a,ha,hagree⟩ := ha
  obtain ⟨c,hc,hslice⟩ := uniform_slice r
  refine ⟨a*c,?_⟩
  intro t ht
  obtain ⟨P,hP⟩ := hagree t ht
  refine ⟨P,?_⟩
  intro p d _ hp _hd h i A ξ q hq he
  obtain ⟨B,hB,hprob,e,hsize,G,hk,hg,g,hpoly,F,hF,hgood⟩ :=
    hP hp (A ∘ front h) q hq.1 he
  have hta : 2 ≤ t^a := ht.trans (Nat.le_self_pow (by omega) _)
  have hscale : a ≤ a*c := Nat.le_mul_of_pos_right _ hc
  refine ⟨B,hB,(bit_mono (Nat.mul_le_mul_left _ hscale)).trans hprob,?_⟩
  intro u hu
  obtain ⟨ρ,hρ,hh⟩ := hslice hta hsize G hk hg _ (hpoly.comp_add (extend h) u) F hF i
  rw [pow_mul]
  refine ⟨ρ,hρ,?_⟩
  intro b hb y y'
  have hb' : B (u + extend h b) := by rwa [add_comm]
  obtain ⟨hsize',heq⟩ := hgood _ hb'
  have he' (z : ZMod p) : Gowers.e (q (u + extend h b) * z.val) = chi (ξ b) z := by
    simpa only [Function.comp_apply,map_add,hu,zero_add,front_extend] using hq.2.2 (u + extend h b) z
  rw [cosine,cosine,← he',← he']
  exact hh b hsize' _ (hq.2.1 _) heq y y'

#print axioms descriptors
end Cyclic.Orders.Fibre
end
