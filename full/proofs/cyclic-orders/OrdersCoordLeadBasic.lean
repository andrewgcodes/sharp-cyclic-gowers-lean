import OrdersBalanceDefs
import OrdersControlNewton

/-! Forward differences at zero, their scalar and vector forms,
and the top Newton coefficient of an integer-time polynomial. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

def sLead : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => sLead k (fun n => f (n+1) - f n)

lemma lead_apply (k : ℕ) (g : ℤ → Vec d) (i : Fin d) :
    lead k g i = sLead k (fun n => g n i) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => rw [lead,sLead,ih]; rfl

lemma pairing_lead (k : ℕ) (l : Z d) (g : ℤ → Vec d) :
    pairing l (lead k g) = sLead k (fun n => pairing l (g n)) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [lead,sLead,ih,map_sub]

lemma lead_map (k : ℕ) (A : Vec d →ₗ[ℝ] Vec e) (g : ℤ → Vec d) :
    lead k (fun n => A (g n)) = A (lead k g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [lead,← map_sub,ih]

lemma lead_sub (k : ℕ) (g h : ℤ → Vec d) :
    lead k (fun n => g n - h n) = lead k g - lead k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
    rw [lead,lead,lead,← ih]
    congr 1
    funext n
    abel

lemma sLead_sub (k : ℕ) (f g : ℤ → ℝ) :
    sLead k (fun n => f n - g n) = sLead k f - sLead k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [sLead,sLead,sLead,← ih]
    congr 1
    funext n
    abel

lemma sLead_add (k : ℕ) (f g : ℤ → ℝ) :
    sLead k (fun n => f n + g n) = sLead k f + sLead k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [sLead,sLead,sLead,← ih]
    congr 1
    funext n
    abel

lemma sLead_mul (k : ℕ) (c : ℝ) (f : ℤ → ℝ) :
    sLead k (fun n => c * f n) = c * sLead k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [sLead,sLead,← ih]; simp only [mul_sub]

lemma sLead_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → ℤ → ℝ) :
    sLead k (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, sLead k (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sLead,← sum_sub_distrib]
    exact ih (fun i n => f i (n+1) - f i n)

lemma sLead_coeff (k : ℕ) (f : ℝ → ℝ) :
    sLead k (fun n => f (n:ℝ)) = Period.coeff f k := by
  induction k generalizing f with
  | zero => simp [sLead,Period.coeff]
  | succ k ih =>
    rw [sLead,Period.coeff,← ih]
    simp only [Period.delta,Int.cast_add,Int.cast_one]

lemma sLead_bin (k j : ℕ) :
    sLead k (fun n => Period.bin j (n:ℝ)) = if j = k then 1 else 0 := by
  rw [sLead_coeff,Period.coeff_bin]

lemma sLead_integral (k : ℕ) (hf : ∀ n, ∃ z : ℤ, f n = z) :
    ∃ z : ℤ, sLead k f = z := by
  induction k generalizing f with
  | zero => exact hf _
  | succ k ih =>
    rw [sLead]
    apply ih
    intro n
    obtain ⟨a,ha⟩ := hf (n+1)
    obtain ⟨b,hb⟩ := hf n
    exact ⟨a-b,by rw [ha,hb,Int.cast_sub]⟩

lemma curve_id : curveGrading.deg 1 (fun n : ℤ => (n:ℝ)) :=
  ⟨Polynomial.X,by simp,by simp⟩

lemma curve_real (hf : curveGrading.deg k f) :
    ∃ q, Period.uni.deg k q ∧ ∀ n, f n = q (n:ℝ) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨fun t => p.eval t,⟨p,hp,fun _ => rfl⟩,he⟩

lemma curve_diff (hf : curveGrading.deg (k+1) f) (h : ℤ) :
    curveGrading.deg k (fun n => f (n+h) - f n) := by
  obtain ⟨q,hq,he⟩ := curve_real hf
  obtain ⟨p,hp,hv⟩ := Period.degree_diff hq h
  refine ⟨p,hp,fun n => ?_⟩
  simp only [he,Int.cast_add]
  exact hv _

lemma curve_translate (hf : curveGrading.deg k f) (h : ℤ) :
    curveGrading.deg k (fun n => f (n+h)) := by
  obtain ⟨q,hq,he⟩ := curve_real hf
  obtain ⟨p,hp,hv⟩ := Period.degree_shift hq h
  exact ⟨p,hp,fun n => by simp only [he,Int.cast_add]; exact hv _⟩

lemma sLead_zero_of_lt (hf : curveGrading.deg j f) (hj : j < k) : sLead k f = 0 := by
  induction j generalizing f k with
  | zero =>
    obtain ⟨q,hq,he⟩ := curve_real hf
    cases k with
    | zero => omega
    | succ k =>
      have hv : f = fun n : ℤ => q (n:ℝ) := funext he
      rw [hv,sLead_coeff,Period.coeff]
      have hz : Period.delta q = fun _ => 0 := funext fun t =>
        sub_eq_zero.mpr (Period.uni_constant hq _ _)
      rw [hz,Period.coeff_zero]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => rw [sLead]; exact ih (curve_diff hf 1) (by omega)

theorem deg_of_sLead_zero (hf : curveGrading.deg (k+1) f) (h : sLead (k+1) f = 0) :
    curveGrading.deg k f := by
  obtain ⟨q,hq,he⟩ := curve_real hf
  have hv : f = fun n : ℤ => q (n:ℝ) := funext he
  rw [hv,sLead_coeff] at h
  have hn : f = fun n : ℤ => ∑ j : Fin (k+1+1), Period.coeff q j * Period.bin j (n:ℝ) :=
    funext fun n => (he n).trans (congrFun (Period.newton hq) (n:ℝ)).symm
  rw [hn]
  apply curveGrading.sum (f := fun (j : Fin (k+1+1)) n => Period.coeff q j * Period.bin j (n:ℝ))
  intro j _
  by_cases hj : j.val = k+1
  · simp only [hj,h,zero_mul]
    exact curveGrading.const 0
  exact curveGrading.scale _ (curveGrading.mono (by omega : j.val ≤ k)
    (Period.bin_deg curveGrading curve_id j.val))

#print axioms lead_apply
#print axioms pairing_lead
#print axioms sLead_bin
#print axioms sLead_zero_of_lt
#print axioms deg_of_sLead_zero
end Cyclic.Orders.Nil.Balance
