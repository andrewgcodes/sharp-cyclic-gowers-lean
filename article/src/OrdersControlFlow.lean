import OrdersControlJetLaw
import OrdersControlRound

/-! The suspension in ordered coordinates. A lattice-valued curve
on integer times yields a real one-parameter group with lattice period. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
set_option autoImplicit false
variable {d N : ℕ} (G : Model d)

def tick (x : Jet G) := clock G ((raw G).encode x)
def atTime (x : Jet G) := value G ((raw G).encode x)

lemma ext_ordered {x y : Jet G} (ht : tick G x = tick G y)
    (he : ∀ s, atTime G x s = atTime G y s) : x = y :=
  (raw G).encode_injective (ext_jet G ht he)

@[simp] lemma tick_zero : tick G 0 = 0 := by simp [tick]
@[simp] lemma atTime_zero (s : ℝ) : atTime G 0 s = 0 := by simp [atTime]

lemma tick_mul (x y : Jet G) : tick G ((H G).mul x y) = tick G x + tick G y := by
  unfold tick H
  rw [Raw.encode_mul]
  exact clock_join G _ _

lemma atTime_mul (x y : Jet G) (s : ℝ) :
    atTime G ((H G).mul x y) s = G.mul (atTime G x (s+tick G y)) (atTime G y s) := by
  unfold atTime H
  rw [Raw.encode_mul]
  exact value_join G _ _ _

lemma tick_int {x : Jet G} (hx : integral x) : ∃ n : ℤ, tick G x = n :=
  (raw G).encode_integral hx _

lemma atTime_int {x : Jet G} (hx : integral x) (n : ℤ) : integral (atTime G x n) :=
  integral_value G ((raw G).encode_integral hx) n

def flow (γ : ℝ → Vec d) (t : ℝ) := (raw G).decode (pack G t (difference G γ t))

@[simp] lemma tick_flow (γ : ℝ → Vec d) (t : ℝ) : tick G (flow G γ t) = t := by
  simp [tick,flow]

variable {G} {γ : ℝ → Vec d}

lemma atTime_flow (hγ : Regular G γ) (t s : ℝ) :
    atTime G (flow G γ t) s = difference G γ t s := by
  rw [atTime,flow,Raw.encode_decode,value_pack G (hγ.difference_deg t)]

theorem flow_add (hγ : Regular G γ) (s t : ℝ) :
    flow G γ (s+t) = (H G).mul (flow G γ s) (flow G γ t) := by
  apply ext_ordered G
  · simp [tick_mul]
  intro u
  simp only [atTime_mul,tick_flow,atTime_flow hγ,difference,G.assoc,
    G.inv_mul_cancel,add_assoc,add_comm t s]

lemma flow_zero (hγ : Regular G γ) : flow G γ 0 = 0 := by
  apply ext_ordered G (by simp)
  intro s
  rw [atTime_flow hγ,difference,add_zero,G.mul_inv,atTime_zero]

lemma flow_pow (hγ : Regular G γ) (s : ℝ) (n : ℕ) :
    (H G).pow (flow G γ s) n = flow G γ (n*s) := by
  induction n with
  | zero => simp [flow_zero hγ]
  | succ n ih => rw [Model.pow_succ,ih,Nat.cast_succ,add_mul,one_mul,flow_add hγ]

lemma flow_grid (hγ : ∀ z : ℤ, integral (γ z)) : integral (flow G γ 1) := by
  apply (raw G).decode_integral
  refine integral_pack G ⟨1,by simp⟩ ?_
  intro n
  rw [difference,← Nat.cast_succ]
  exact G.mul_integral (by simpa using hγ (n+1)) (G.inv_integral (by simpa using hγ n))

variable [NeZero N]

theorem flow_linear (hγ : Regular G γ) (hi : ∀ z : ℤ, integral (γ z)) :
    (H G).Linear N (flow G γ (1/N)) := by
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Model.Linear,flow_pow hγ,mul_one_div,div_self hN]
  exact flow_grid hi

theorem flow_orbit (hγ : Regular G γ) (x : ZMod N) :
    (H G).orbit (flow G γ (1/N)) x = flow G γ (x.val/N) := by
  rw [Model.orbit,flow_pow hγ,mul_one_div]

#print axioms flow_add
#print axioms flow_linear
#print axioms flow_orbit
end Cyclic.Orders.Nil.Period
