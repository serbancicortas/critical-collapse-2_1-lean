module

public import CriticalCollapse.Proofs.CextO2.Iteration

@[expose] public section

namespace CriticalCollapse.CextO2

open Set
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-argument, connectedness/iteration assembly
: the exact finite-value initial-segment, base,
lagged recurrence, closure and extension outputs imply finiteness and one
uniform bound on the entire open interval. The analytic closure and
extension outputs remain explicit predecessor inputs. -/
theorem gtCtPersL_jArgument_of_inputs {a ε A B b : ℝ} {T : ℝ → ℝ≥0∞}
    (ha : 0 < a) (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hdown : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, s ≤ t → T t < ⊤ → T s < ⊤)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → T τ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 a, 3*ε < τ → T τ < ⊤ →
      T τ ≤ ENNReal.ofReal B + ENNReal.ofReal A*T (τ-ε))
    (hclosed : ∀ τ ∈ Ioo 0 a,
      (∀ s ∈ Ioo 0 τ, T s ≤ ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε)))) → T τ < ⊤)
    (hopen : ∀ τ ∈ Ioo 0 a, T τ < ⊤ → ∃ s ∈ Ioo τ a, T s < ⊤) :
    ∀ τ ∈ Ioo 0 a, T τ < ⊤ ∧
      T τ ≤ ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε))) := by
  have hbound := gtCtPersL_fixedStep_bound hε hA hB hb hdown hbase hstep
  let J : Set ℝ := {τ | τ ∈ Ioo 0 a ∧ T τ < ⊤}
  have hne : J.Nonempty := by
    let τ := min (a/2) ε
    have hτ0 : 0 < τ := lt_min (by linarith) hε
    have hτa : τ < a := (min_le_left _ _).trans_lt (by linarith)
    exact ⟨τ,⟨hτ0,hτa⟩,(hbase τ ⟨hτ0,hτa⟩
      (by have := min_le_right (a/2) ε; dsimp [τ]; linarith)).trans_lt ENNReal.ofReal_lt_top⟩
  have hbdd : BddAbove J := ⟨a, fun τ hτ => hτ.1.2.le⟩
  have hsup0 : 0 < sSup J := by
    obtain ⟨τ,hτ⟩ := hne
    exact hτ.1.1.trans_le (le_csSup hbdd hτ)
  have hsupa : sSup J ≤ a := csSup_le hne (fun _ hτ => hτ.1.2.le)
  have hsupEq : sSup J = a := by
    by_contra he
    have hlt : sSup J < a := lt_of_le_of_ne hsupa he
    have hlim : ∀ s ∈ Ioo 0 (sSup J),
        T s ≤ ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε))) := by
      intro s hs
      obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup hne hs.2
      have hsa : s ∈ Ioo 0 a := ⟨hs.1,hs.2.trans hlt⟩
      exact hbound s hsa (hdown s hsa t ht.1 hst.le ht.2)
    have hf := hclosed (sSup J) ⟨hsup0,hlt⟩ hlim
    obtain ⟨s,hs,hfs⟩ := hopen (sSup J) ⟨hsup0,hlt⟩ hf
    have hmem : s ∈ J := ⟨⟨hsup0.trans hs.1,hs.2⟩,hfs⟩
    exact (not_lt_of_ge (le_csSup hbdd hmem)) hs.1
  intro τ hτ
  have hτsup : τ < sSup J := by rw [hsupEq]; exact hτ.2
  obtain ⟨s,hs,hτs⟩ := exists_lt_of_lt_csSup hne hτsup
  have hf := hdown τ hτ s hs.1 hτs.le hs.2
  exact ⟨hf,hbound τ hτ hf⟩

end CriticalCollapse.CextO2
