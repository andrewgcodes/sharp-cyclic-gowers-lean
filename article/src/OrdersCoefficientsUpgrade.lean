import OrdersCoefficientsHeight

/-! From rational to integral capture, always reflecting the original
constraints based in the retained set. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Upgrade
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {k c m n t d : ℕ}

lemma Upgrade.rate_pos (k : ℕ) : 1 ≤ rate k := by unfold rate; exact Nat.succ_le_of_lt (by positivity)

lemma Upgrade.width_ge (hc : 1 ≤ c) : m+(k+1) ≤ width k c m :=
  (Nat.le_add_left (m+(k+1)) _).trans (Nat.le_self_pow (by omega) _)

lemma Upgrade.cost_le {r : ℕ} (hr : r ≤ width k c m + m) :
    liftCost k r (width k c m * (2^(k+1)*t)) (2^(k+1) * t) ≤ cost k c m * t := by
  unfold cost liftCost
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hr)).trans_eq
  ring

theorem integral_of_rational (hrat : RationalHeight (k+1)) : IntegralHeight (k+1) := by
  obtain ⟨c,hc,hr⟩ := hrat
  obtain ⟨a,ha,h⟩ := metric_lift k
  obtain ⟨e,he⟩ := small k c
  let J := (c*rate k+2)*2^(k+1)
  let C := a*J+e+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B hB A q P hq hE
  obtain ⟨S,hs,hpr,hmark⟩ := mark A q B P (by omega) hE
  have h1 := hmark S (fun _ h => h) hpr
  rw [show (2*n+2*n)*2^(k+1) = rate k*n by unfold rate; ring] at h1
  have h2 := hn.trans (Nat.le_mul_of_pos_left _ (rate_pos k))
  have h3 : rate k*n ≤ size k m := (Nat.mul_le_mul_left _ hm).trans (Nat.le_add_right _ _)
  have h4 : m+(k+1) ≤ size k m := Nat.le_add_left _ _
  have h5 : m ≤ size k m := (Nat.le_add_right _ _).trans h4
  have h6 := (symbols_mono (q := q) hs).trans (hq.trans (Nat.pow_le_pow_right (by decide) h5))
  have h7 : eps (rate k*n) ≤ pr (event (k := k+1) S q
      (Thick B (2^(k+1)*t) (RBox (size k m) P))) :=
    h1.trans (Cube.pr_mono (event_mono (fun _ h => h) fun _ h =>
      h.mono le_rfl (fun _ hy => (hy.mono h4).rational)))
  obtain ⟨T,r,U,ht,hT,hu,hsrc,hfit⟩ := hr h2 h3 (hd.trans h5) B hB S q P h6 h7
  have h8 := hmark T ht hT
  rw [show (c*(rate k*n)+2*n)*2^(k+1) = J*n by unfold J; ring] at h8
  have h9 : eps (J*n) ≤ pr (event (k := k+1) T q
      (Thick B (2^(k+1)*t) (IBox (width k c m) (Fin.append U P)))) :=
    h8.trans (Cube.pr_mono (event_mono (fun _ h => h) fun _ h =>
      h.mono le_rfl (fun _ hy => (hy.mono (width_ge hc)).right U)))
  have h10 (x) (hx : T x) : Thick B (width k c m*(2^(k+1)*t))
      (RBox (width k c m) (Fin.append U P)) (q x) :=
    (hfit x hx).mono le_rfl (fun _ hy => hy.left P)
  obtain ⟨X,N,hX,hden,hpos,hN,hout⟩ := h B hB T q _ h10 h9
  have hgt : width k c m + m + cost k c m + bits k c m ≤ m^C :=
    (he m (by omega)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  have hdim : r+d ≤ width k c m + m := Nat.add_le_add hu hd
  have hw : liftBits k (r+d) (width k c m) ≤ m^C :=
    (liftBits_mono hdim).trans ((Nat.le_add_left _ _).trans hgt)
  have hcost : cost k c m ≤ m^C := by omega
  have hden' : eps (C*n) ≤ pr X := by
    rw [← mul_assoc] at hden
    exact (eps_le (Nat.mul_le_mul_right _ (by unfold C; omega))).trans hden
  refine ⟨X,r+d,N,Fin.append U P,fun x hx => hs x (ht x (hX x hx)),hden',by omega,hpos,
    hN.trans (Nat.pow_le_pow_right (by decide) hw),?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rcases hsrc i with ⟨y,hy,he⟩|h
      · exact Or.inl ⟨y,hs _ hy,he⟩
      · exact Or.inr h
    | right i =>
      rw [Fin.append_right]
      exact Or.inr ⟨i,rfl⟩
  · intro x hx
    apply (hout x hx).mono _ (fun _ hy => hy.mono hw)
    exact (cost_le hdim).trans (Nat.mul_le_mul_right _ hcost)

#print axioms integral_of_rational
end Cyclic.Orders.Coefficients
end
