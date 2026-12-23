import OrdersNetworkExactFourAverage

/-! The two observations have finite alphabets even for a general
ambient group. Read the signed sum through a finite faithful model.
The partner tuple is never included in the observation. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G]
variable (X : ω → G)

def report (k : ℕ) (g : Tree ω k → Prop) (x : Tree ω k) : G × Bool :=
  (walk X k x,decide (g x))

def outcomes (ν : Law ω) (k : ℕ) (g : Tree ω k → Prop) : Law (G × Bool) :=
  (powerLaw ν k).map (report X k g)

def update (ν : Law ω) (k : ℕ) (g : Tree ω k → Prop) (z : G × Bool) : Law ω :=
  ((powerLaw ν k).post (report X k g) z).map (first k)

lemma barycentre (ν : Law ω) (k) (g : Tree ω k → Prop) :
    (outcomes X ν k g).bind (update X ν k g) = ν := by
  unfold outcomes update
  rw [Law.avg_post_map,first_law]

def miss (Q : Prop) : ℝ := if Q then 0 else 1

lemma miss_nn (Q : Prop) : 0 ≤ miss Q := by unfold miss; split <;> norm_num

variable {V : Type} [AddCommGroup V] (Y : ω → V)
variable (ν : Law ω) (P : Law ω → Prop) (g : Tree ω k → Prop)

def Advances (Y : ω → V) (ν : Law ω) (P : Law ω → Prop) (g : Tree ω k → Prop) :=
  ∀ (z : V) (ρ : Law ω), (∀ i, 0 < ρ.mass i →
    ∃ w, 0 < (powerLaw ν k).mass w ∧ g w ∧ walk Y k w = z ∧ first k w = i) → P ρ

lemma Advances.update_good
    (hX : ∀ x y, walk X k x = walk X k y → walk Y k x = walk Y k y)
    (h : Advances Y ν P g) (x) (hx : 0 < (powerLaw ν k).mass x) (hg : g x) :
    P (update X ν k g (report X k g x)) := by
  let Q := powerLaw ν k
  let R := report X k g
  apply h (walk Y k x)
  intro i hi
  obtain ⟨u,hu,he⟩ := ((Q.post R (R x)).map_support (first k) i).mp hi
  obtain ⟨hu',hp⟩ := Q.post_support R (Q.mass_map_pos R hx) hu
  obtain ⟨hw,hb⟩ := Prod.mk.inj hu'
  exact ⟨u,hp,of_decide_eq_true (hb.trans (decide_eq_true hg)),hX _ _ hw,he⟩

lemma failure_le
    (hX : ∀ x y, walk X k x = walk X k y → walk Y k x = walk Y k y)
    (Q : Prop) (h : Q → Advances Y ν P g)
    {δ : ℝ} (he : (powerLaw ν k).probability (fun w => ¬g w) ≤ δ) :
    (outcomes X ν k g).avg (fun z => miss (P (update X ν k g z))) ≤ miss Q + δ := by
  rw [outcomes,Law.avg_map]
  apply le_trans _ (add_le_add le_rfl he)
  rw [Law.probability,← (powerLaw ν k).avg_const (miss Q),← Law.avg_add]
  apply Law.avg_mono
  intro x hx
  by_cases hq : Q
  · by_cases hg : g x
    · have hh := Advances.update_good X Y ν P g hX (h hq) x hx hg
      simp [miss,hq,hg,hh]
    · simp only [miss,if_pos hq,if_pos hg]
      split <;> norm_num
  · unfold miss
    split_ifs <;> norm_num

#print axioms barycentre
#print axioms failure_le
end Retain
end Cyclic.Orders.NearFour.Exact
end
