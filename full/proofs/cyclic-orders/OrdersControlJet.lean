import OrdersControlRegular
import OrdersShortRawDefs

/-! The raw jet coordinates comprise the clock and a binomial expansion
of degree strictly less than each original coordinate weight. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Finset
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

abbrev Slot (G : Model d) := Option ((i : Fin d) × Fin (G.w i))
def dim := Fintype.card (Slot G)

theorem dim_eq : dim G = 1 + ∑ i, G.w i := by
  simp [dim,Slot,Fintype.card_sigma,add_comm]

theorem dim_bound : dim G ≤ 1 + G.step*d := by
  rw [dim_eq]
  apply Nat.add_le_add_left
  simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => G.degree i)

def wt : Slot G → ℕ
  | none => 1
  | some ⟨i,j⟩ => G.w i - j.val

def order : Fin (dim G) ≃ Slot G :=
  let e := (Fintype.equivFin (Slot G)).symm
  (Tuple.sort (fun j => wt G (e j))).trans e

def key (s : Slot G) : Fin (dim G) := (order G).symm s
def weight (i : Fin (dim G)) := wt G (order G i)
@[simp] lemma weight_key (s : Slot G) : weight G (key G s) = wt G s := by simp [weight,key]

lemma keys {P : Fin (dim G) → Prop} (ht : P (key G none))
    (hc : ∀ i j, P (key G (some ⟨i,j⟩))) (a) : P a := by
  obtain ⟨s,rfl⟩ := (order G).symm.surjective a
  rcases s with _ | ⟨i,j⟩
  · exact ht
  exact hc i j

lemma positive (a) : 1 ≤ weight G a := by
  apply keys G (P := fun a => 1 ≤ weight G a) _ _ a
  · rw [weight_key];exact le_rfl
  intro i j
  rw [weight_key,wt];omega

lemma degree (a) : weight G a ≤ max 1 G.step := by
  apply keys G (P := fun a => weight G a ≤ max 1 G.step) _ _ a
  · rw [weight_key];exact le_max_left _ _
  intro i j
  rw [weight_key,wt];have := G.degree i;omega

lemma sorted : Monotone (weight G) :=
  Tuple.monotone_sort (fun j => wt G ((Fintype.equivFin (Slot G)).symm j))

abbrev Jet (G : Model d) := Vec (dim G)
def clock (x : Jet G) := x (key G none)
def terms (x : Jet G) (i : Fin d) (j : Fin (G.w i)) := x (key G (some ⟨i,j⟩))
def value (x : Jet G) (t : ℝ) : Vec d := fun i => curve (terms G x i) t

def pack (s : ℝ) (p : ℝ → Vec d) : Jet G := fun i =>
  match order G i with
  | none => s
  | some ⟨a,j⟩ => coeff (fun t => p t a) j

@[simp] lemma clock_pack (s : ℝ) (p : ℝ → Vec d) : clock G (pack G s p) = s := by
  simp [clock,pack,key]
@[simp] lemma terms_pack (s : ℝ) (p : ℝ → Vec d) (i : Fin d) (j : Fin (G.w i)) :
    terms G (pack G s p) i j = coeff (fun t => p t i) j := by simp [terms,pack,key]

lemma value_lower (x : Jet G) : Lower G (value G x) := fun _ => degree_curve _
lemma recover (x : Jet G) (i : Fin d) (j : Fin (G.w i)) :
    coeff (fun t => value G x t i) j = terms G x i j := curve_coeff _ _

lemma value_pack {p : ℝ → Vec d} (hp : Lower G p) (s t : ℝ) :
    value G (pack G s p) t = p t := by
  funext i
  have hn : ∀ n : ℕ, 1 ≤ n → ∀ f : ℝ → ℝ, uni.deg (n-1) f →
      curve (fun j : Fin n => coeff f j) t = f t := by
    intro n hn f hf
    cases n with
    | zero => omega
    | succ n => exact congrFun (newton (k := n) hf) t
  have he : terms G (pack G s p) i =
      fun j : Fin (G.w i) => coeff (fun u => p u i) j := funext (terms_pack _ _ _ _)
  rw [value,he]
  exact hn _ (G.positive i) _ (hp i)

lemma ext_jet {x y : Jet G} (ht : clock G x = clock G y)
    (he : ∀ s, value G x s = value G y s) : x = y := by
  funext i
  apply keys G (P := fun a => x a = y a) ht _ i
  intro j b
  change terms G x j b = terms G y j b
  rw [← recover,← recover,show value G x = value G y from funext he]

@[simp] lemma clock_zero : clock G 0 = 0 := rfl
@[simp] lemma value_zero (t : ℝ) : value G 0 t = 0 := by
  funext i;simp [value,curve,terms]

lemma integral_value {x : Jet G} (hx : integral x) (n : ℤ) : integral (value G x n) := by
  intro i
  choose a ha using fun j : Fin (G.w i) => hx (key G (some ⟨i,j⟩))
  choose b hb using fun j : Fin (G.w i) => bin_int j n
  refine ⟨∑ j, a j*b j,?_⟩
  simp only [value,curve,terms,ha,hb,Int.cast_sum,Int.cast_mul]

lemma integral_pack {s : ℝ} {p : ℝ → Vec d} (hs : ∃ m : ℤ, s = m)
    (hp : ∀ n : ℕ, integral (p n)) : integral (pack G s p) := by
  intro i
  apply keys G (P := fun a => ∃ m : ℤ, pack G s p a = m) _ _ i
  · change ∃ m : ℤ, clock G (pack G s p) = m
    rwa [clock_pack]
  intro j a
  change ∃ m : ℤ, terms G (pack G s p) j a = m
  rw [terms_pack]
  exact coeff_int (fun n => hp n j) _

#print axioms dim_bound
#print axioms value_pack
#print axioms integral_value
#print axioms integral_pack
end Cyclic.Orders.Nil.Period
