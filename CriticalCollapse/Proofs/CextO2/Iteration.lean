module

public import CriticalCollapse.Proofs.CextO.PersistenceBounds

@[expose] public section

namespace CriticalCollapse.CextO2

open Set
open scoped ENNReal BigOperators

/-- The finite-restart affine recursion in GT-CT-PERS-L,
: A=A2, B=A1(1+M), b=CT(1+C(K)M). -/
def restartBound (A B b : ℝ) : ℕ → ℝ
  | 0 => b
  | n+1 => B + A*restartBound A B b n

/-- Graph node GT-CT-PERS-L, discrete Gronwall part
: all finite restart bounds are nonnegative. -/
theorem restartBound_nonneg {A B b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b) :
    ∀ n, 0 ≤ restartBound A B b n := by
  intro n
  induction n with
  | zero => exact hb
  | succ n ih => exact add_nonneg hB (mul_nonneg hA ih)

/-- Graph node GT-CT-PERS-L, discrete Gronwall part
: the bound grows with the permitted restart count. -/
theorem restartBound_mono {A B b : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b) :
    Monotone (restartBound A B b) := by
  apply monotone_nat_of_le_succ
  intro n
  have hn := restartBound_nonneg (by linarith : 0 ≤ A) hB hb n
  change restartBound A B b n ≤ B+A*restartBound A B b n
  nlinarith

/-- Graph node GT-CT-PERS-L, discrete Gronwall part
: the recursion is exactly the source geometric-sum bound. -/
theorem restartBound_eq (A B b : ℝ) (n : ℕ) :
    restartBound A B b n = A^n*b+B*∑ k ∈ Finset.range n, A^k := by
  induction n with
  | zero => simp [restartBound]
  | succ n ih =>
    rw [restartBound,ih,Finset.sum_range_succ']
    simp only [pow_zero,pow_succ']
    rw [← Finset.mul_sum]
    ring

/-- Graph node GT-CT-PERS-L, fixed-step iteration
: on the finite-value initial segment, the source
base bound and lag-epsilon inequality give a bound with a fixed restart count.
The finite-value condition is retained exactly until the separate J-argument. -/
theorem gtCtPersL_fixedStep_bound {a ε A B b : ℝ} {T : ℝ → ℝ≥0∞}
    (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hdown : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, s ≤ t → T t < ⊤ → T s < ⊤)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → T τ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 a, 3*ε < τ → T τ < ⊤ →
      T τ ≤ ENNReal.ofReal B + ENNReal.ofReal A*T (τ-ε)) :
    ∀ τ ∈ Ioo 0 a, T τ < ⊤ →
      T τ ≤ ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε))) := by
  have hA0 : 0 ≤ A := by linarith
  have hnonneg := restartBound_nonneg hA0 hB hb
  have hmono := restartBound_mono hA hB hb
  have hind : ∀ n : ℕ, ∀ τ ∈ Ioo 0 a, τ ≤ ((n:ℝ)+3)*ε → T τ < ⊤ →
      T τ ≤ ENNReal.ofReal (restartBound A B b n) := by
    intro n
    induction n with
    | zero =>
      intro τ hτ hτn _
      exact hbase τ hτ (by simpa using hτn)
    | succ n ih =>
      intro τ hτ hτn hfin
      by_cases hsmall : τ ≤ 3*ε
      · exact (hbase τ hτ hsmall).trans (ENNReal.ofReal_le_ofReal (hmono (Nat.zero_le _)))
      · have hlarge : 3*ε < τ := lt_of_not_ge hsmall
        have hprev : τ-ε ∈ Ioo 0 a := ⟨by linarith,by linarith [hτ.2]⟩
        have hpfin := hdown (τ-ε) hprev τ hτ (by linarith) hfin
        have hpn : τ-ε ≤ ((n:ℝ)+3)*ε := by
          push_cast at hτn
          nlinarith
        have hi := ih (τ-ε) hprev hpn hpfin
        calc T τ ≤ ENNReal.ofReal B+ENNReal.ofReal A*T (τ-ε) := hstep τ hτ hlarge hfin
          _ ≤ ENNReal.ofReal B+ENNReal.ofReal A*ENNReal.ofReal (restartBound A B b n) := by gcongr
          _ = ENNReal.ofReal (restartBound A B b (n+1)) := by
            rw [← ENNReal.ofReal_mul hA0,← ENNReal.ofReal_add hB (mul_nonneg hA0 (hnonneg n))]
            rfl
  intro τ hτ hfin
  apply hind _ τ hτ ?_ hfin
  have hn := Nat.le_ceil (a/ε)
  have haN : a ≤ (Nat.ceil (a/ε):ℝ)*ε := (div_le_iff₀ hε).mp hn
  nlinarith [hτ.2]

end CriticalCollapse.CextO2
