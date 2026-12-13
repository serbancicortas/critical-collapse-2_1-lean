module

public import CriticalCollapse.Proofs.CextO2.Iteration

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L: fixed-step induction
on J only needs the base bound on J. Every earlier triangle encountered by the induction
is finite by restriction, so base finiteness is not an additional root premise. -/
theorem gtCtPersL_fixedStep_bound_on_J {a ε A B b : ℝ} {T : ℝ → ℝ≥0∞}
    (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hdown : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, s ≤ t → T t < ⊤ → T s < ⊤)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → T τ < ⊤ → T τ ≤ ENNReal.ofReal b)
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
      intro τ hτ hτn hfin
      exact hbase τ hτ (by simpa using hτn) hfin
    | succ n ih =>
      intro τ hτ hτn hfin
      by_cases hsmall : τ ≤ 3*ε
      · exact (hbase τ hτ hsmall hfin).trans (ENNReal.ofReal_le_ofReal (hmono (Nat.zero_le _)))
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

end CriticalCollapse.Pers259
