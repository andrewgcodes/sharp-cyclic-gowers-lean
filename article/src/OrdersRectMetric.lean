import OrdersRectMetricPay

/-! Metric chain return, §§3–4. Equation (6) implies (9), with the
original pure coordinate controls and arbitrary stable output cost. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Coefficients Denom.Exact
set_option autoImplicit false

lemma growth (m : ℕ) : Growth (fun L => fullCost (bits m L)) := by
  have h : Growth (bits m) := (Growth.const (3^m)).mul Growth.base
  have hc : Growth (fun L => colCost (bits m L)) :=
    ((Growth.const 4).mul h).add (Growth.const 3)
  have hr : Growth (fun L => rowCost (bits m L)) :=
    ((((h.add h).add (Growth.const 1)).pow 6).pow 5).add hc
  exact ((Growth.const 4).mul (hr.pow 5)).add (Growth.const 3)

lemma full_ge (K : ℕ) : 5*K+1 ≤ fullCost K := by
  have h : colCost K ≤ evalCost K :=
    (Nat.le_add_left (colCost K) (splitBits (K+K+1))).trans (Nat.le_self_pow (by decide) _)
  unfold colCost at h
  unfold fullCost
  omega

def price (m : ℕ) := 7*(1+(fee+fee+fee))*(2*(2^m*64))

lemma price_bound (m n : ℕ) : 7*rowTags (rate m n) = price m*n := by
  unfold price rowTags rate
  ring

lemma rate_ge (m n : ℕ) : n ≤ rate m n :=
  (Nat.le_mul_of_pos_left n (by decide : 0 < 64)).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^m)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

theorem reduce (m r : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {n L t d e : ℕ}, 2 ≤ n → n ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (B : Balls V), Short.Lift.Stable B →
      ∀ {A : Finset V} {F : H → Tab m r H V} {P : Fin e → V}
        {T : Tab m r H (Fin d → ℚ)} {S : H → Prop} {M : H → (Fin d → ℚ) →ₗ[ℚ] V},
        Drop.Metric.Eq6 B A t n L F P T S M →
      ∃ (k : ℕ) (P' : Fin k → V) (Z : Tab m r H (Fin d → ℚ)) (S' : H → Prop)
        (N : H → (Fin d → ℚ) →ₗ[ℚ] V), Eq9 B A (L^c*t) (c*n) (L^c) F P' Z S' N := by
  obtain ⟨a,ha⟩ := growth m
  let c := price m+a+1
  refine ⟨c,by unfold c; omega,?_⟩
  intro n L t d e hn hL H V _ _ _ _ C hC A F P T S M h
  obtain ⟨h,⟨g⟩⟩ := h
  have hp := hn.trans hL
  have hbits : fullCost (bits m L) ≤ L^c :=
    (ha L hp).trans (Nat.pow_le_pow_right (by omega) (by unfold c; omega))
  have he := (full_ge _).trans hbits
  have hk := bits_ge m L
  have htag : 7*rowTags (rate m n) ≤ c*n :=
    (price_bound _ _).le.trans (Nat.mul_le_mul_right _ (by unfold c; omega))
  have hr : rate m n ≤ rowTags (rate m n) := Nat.le_add_right _ _
  have hn' := rate_ge m n
  obtain ⟨G,hG,heG,hp'⟩ := ready g hC hn hp h.dim h.code
  obtain ⟨u,s,hs⟩ := freeze hp'
  obtain ⟨k,hw,W,hW,hpW,h₀,h₁,h₂,h₃⟩ := pay g u s hp hk h.sources h.width
  refine ⟨k,W,G,active g u s,N₁ g u s,⟨h.dim.trans (by omega),by omega,
    fun i => (hW i).mono (by omega),code_mono hG htag (by omega),
    fun b => (cols g b u s).mono (by omega),?_,N₂ g u s,N₃ g u s,u,?_⟩⟩
  · intro b hb
    exact (fit g h hpW hb heG).mono (by omega)
      (fun _ h => Near.mono h (by omega : bits m L ≤ L^c))
  · refine (eps_le (by omega : rowTags (rate m n) ≤ c*n)).trans
      (hs.trans (Cube.pr_mono ?_))
    rintro ⟨p,b,b'⟩ ⟨ht,hf⟩
    obtain ⟨hb,Y,hY,hy⟩ := mixed g hC (hp.trans hk) (h.dim.trans hk)
      (a := b) (b := b') (F := G p) (hG.2.2 p) ht hf h₀ h₁ h₂ h₃
    exact ⟨hb,Y,hY.mono (by omega),fun z x => (hy z x).mono hbits⟩

#print axioms reduce
end Cyclic.Orders.Rect.Metric
end
