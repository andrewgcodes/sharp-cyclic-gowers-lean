import OrdersPartnersNearFourUpdate

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

open Law.Side
variable (p : Law ω) (Q R R' : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G)

theorem updated_error (h : Sim p T S R) (hp : Sim p T Sp R')
    (Z : Law G) (b : ℝ) (hz : Z.opp = Z) (ha : Z.Affordable N b) :
    let w := (both p Q R R' N u T S Sp).updated T
    w.err Z (D ∘ left) (Dp ∘ right) ≤ p.err Z S Sp + 8*b := by
  let q := both p Q R R' N u T S Sp
  obtain ⟨hl,hr⟩ := both_valid p Q R R' N u T S Sp h hp
  have hb : q.map base = p := p.parallel_base _ _
  have e : q.map (fun i => first (left i) + second (left i) -
      (first (right i) + second (right i))) = p.map (fun i => S i - Sp i) := by
    conv_rhs => rw [← hb]
    rw [Law.map_map]
    apply Law.map_congr
    intro i hi
    rw [Side.sum,Side.sum,hl.total i hi,hr.total i hi]
  have r := q.merge_error ha hz (first ∘ left) (second ∘ left) (first ∘ right)
    (second ∘ right) (noiseA ∘ left) (noiseB ∘ left) (noiseA ∘ right) (noiseB ∘ right)
    (tape ∘ left) (tape ∘ right) (T ∘ base)
    hl.noises.1 hl.noises.2 hr.noises.1 hr.noises.2
  apply le_trans r
  change Z.cost (q.map (fun i => first (left i) + second (left i) -
      (first (right i) + second (right i)))) + 8*b ≤ _
  rw [e]
  exact le_rfl

theorem updated_budget (h : Sim p T S R) (hp : Sim p T Sp R')
    (E : ω → ι) (r : Law ι) (he : p.dominated E r)
    (j b d c : ℝ) (hj : p.CMI S Sp T ≤ j) (hd : p.CKL E T r ≤ d)
    (hc : p.kI T u ≤ c) (hQ : RegularSide q Q R) (hQ' : RegularSide q Q R')
    (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q)
    (hb : drop p T (test Q N) (test R N) u + 4/q ≤ b)
    (hb' : drop p T (test Q N) (test R' N) u + 4/q ≤ b) :
    let w := (both p Q R R' N u T S Sp).updated T
    w.CMI (D ∘ left) (Dp ∘ right) (newT T ∘ base) ≤ j + 2*b ∧
    w.CKL (newE E ∘ base) (newT T ∘ base) (r.prod r) ≤ 2*d + 2*c + j ∧
    w.dominated (newE E ∘ base) (r.prod r) := by
  let q := both p Q R R' N u T S Sp
  obtain ⟨hl,hr⟩ := both_valid p Q R R' N u T S Sp h hp
  have he₁ := hl.dominated E r he
  have he₂ := hr.dominated E r he
  have ht := q.recouple_budget (recA ∘ left) (recB ∘ left) (tape ∘ left)
    (recA ∘ right) (recB ∘ right) (tape ∘ right) (T ∘ base) D Dp
    (E ∘ origin ∘ left) (E ∘ origin ∘ right) r r left right he₁ he₂
    (fun _ _ e => congrArg ((recA ⊗ᵥ recB) ⊗ᵥ (E ∘ origin) ⊗ᵥ tape) e)
    (fun _ _ e => congrArg ((recA ⊗ᵥ recB) ⊗ᵥ (E ∘ origin) ⊗ᵥ tape) e)
    ((both_info p Q R R' N u T S Sp).trans hj)
    ((hl.training hQ hq hg).trans hb) ((hr.training hQ' hq hg).trans hb')
    ((hl.CKL E r).le.trans hd) ((hr.CKL E r).le.trans hd)
    ((hl.tape_info E).trans hc) ((hr.tape_info E).trans hc)
  refine ⟨ht.1,ht.2,?_⟩
  apply map_dominated
  rw [updated,recouple,redraw_base]
  exact q.dominated_prod _ _ r r he₁ he₂

#print axioms updated_error
#print axioms updated_budget

end Cyclic.Orders.NearFour.Kernel
end
