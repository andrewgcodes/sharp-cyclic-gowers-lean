import OrdersPartnersNearFourCore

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

variable {μ : Law ι} {U : ι → Law G} {Z : Law G} {j d a : ℝ}

def merge (U : ι → Law G) (z : ι × ι) := (U z.1).conv (U z.2)

lemma shifted (V : Law G) (x : G) : shift V x = V.conv (Law.pure x) := by
  apply avg_ext
  intro f
  simp

theorem step
    (hf : Core μ (fun i => convPow (sym (U i)) r) Z j d a)
    (N : Law G) (b c : ℝ) (n : ℕ) (hn : 0 < n) (hz : Z.opp = Z)
    (ha : Z.Affordable N c) (hb : 2*j + 2*a + 8*N.rd Z + 2/q ≤ b)
    (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) (hr : q^8 ≤ r) :
    Core (μ.prod μ) (sym ∘ merge U) Z
      (j + 2*(2*b/n + 4/q)) (2*d + 2*(n*b) + j) (a + 8*c) := by
  obtain ⟨ω,τ,_,_,p,E,T,S,Sp,Y,h,hp,he,hj,hd,ha₀⟩ := hf
  let Q := fun i => sym (U (E i))
  let R := fun i => convPow (Q i) r
  let R' := fun i => shift (R i) (Y i)
  have hQ : RegularSide q Q R := by
    intro i f hf
    simpa only [conv_zero] using! mix_shift (U (E i)) (Law.pure 0) hq hg hr f hf
  have hQ' : RegularSide q Q R' := by
    intro i f hf
    simp only [R',shifted]
    exact mix_shift (U (E i)) (Law.pure (Y i)) hq hg hr f hf
  have h1 : p.info N S T ≤ j + a + 2*N.rd Z := by
    have h2 := p.info_coupled Z S Sp T
    have h3 := p.info_change N Z S T
    linarith only [h2,h3,hj,ha₀]
  have h2 : p.info N Sp T ≤ j + a + 2*N.rd Z := by
    have h2 := p.info_coupled Z Sp S T
    rw [CMI_swap,err_symm p Z hz] at h2
    have h3 := p.info_change N Z Sp T
    linarith only [h2,h3,hj,ha₀]
  have h3 : p.kI T (test Q N) ≤ b := by
    linarith only [kI_estimate p T N hQ h hq hg,cost_self N Z hz,h1,hb]
  have h4 : j+a+2*N.rd Z ≤ b := by
    linarith only [hb,h1,p.info_nonneg N S T,N.rd_nonneg Z,(by positivity : 0 ≤ 2/q)]
  obtain ⟨δ,inst,u,hu,hv,hv'⟩ :=
    train p T (test Q N) (test R N) (test R' N) n hn b h3
      ((sim_kI p T R N h).trans (h1.trans h4)) ((sim_kI p T R' N hp).trans (h2.trans h4))
  let w := (both p Q R R' N u T S Sp).updated T
  obtain ⟨hL,hR⟩ := updated_sim p Q R R' N u T S Sp
  obtain ⟨hm,hc,he'⟩ := updated_budget p Q R R' N u T S Sp h hp E μ he
    j (2*b/n+4/q) d (n*b) hj hd hu hQ hQ' hq hg
    (add_le_add_left hv _) (add_le_add_left hv' _)
  have hh := updated_error p Q R R' N u T S Sp h hp Z c hz ha
  have hmerge : (fresh Q : Both ω G δ → Law G) = (sym ∘ merge U) ∘ newE E := by
    funext i
    exact sym_conv _ _
  rw [hmerge] at hL hR
  exact ⟨Redraw (Both ω G δ),(δ × δ) × τ,inferInstance,inferInstance,w,
    newE E ∘ base,newT T ∘ base,D ∘ left,Dp ∘ right,backshift ∘ base,
    hL,hR,he',hm,hc,hh.trans (add_le_add_left ha₀ _)⟩

#print axioms step

end Cyclic.Orders.NearFour.Kernel
end
