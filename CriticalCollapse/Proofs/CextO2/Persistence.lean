module

public import CriticalCollapse.Proofs.CextO2.Closedness
public import CriticalCollapse.Proofs.CextO2.JArgument

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO
open scoped ENNReal

/-- The actual source truncated level-two size T2(tau),
, using 's faithful model-chart carrier. -/
noncomputable def truncatedTopTwo (α τ : ℝ) (Ω r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
    (pullbackRhoT r) (pullbackRhoT φ)

/-- Graph node CTX-PERS(i), conditional assembly after discharging
monotonicity, analytic J-closure, finite-step iteration and connectedness
. Constants and the restart count are fixed before
all fields and developments. Exactly three analytic outputs remain:
the vertex base estimate, the one-step estimate, and the J-open extension. -/
theorem ctxPers_topTwo_of_iteration_inputs
    (a α ε A B b : ℝ) (ha : 0 < a) (hα : 1/2 < α)
    (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    {Λ R : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hbase : ∀ τ ∈ Ioo 0 a, τ ≤ 3*ε → truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 a, 3*ε < τ → truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal B+ENNReal.ofReal A*truncatedTopTwo α (τ-ε) Ω r φ)
    (hopen : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ ∧
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal (restartBound A B b (Nat.ceil (a/ε))) := by
  have hmono := gtCtPersL_truncatedTopTwo_mono (α := α) hdev hfill
  have hdown : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, s ≤ t →
      truncatedTopTwo α t Ω r φ < ⊤ → truncatedTopTwo α s Ω r φ < ⊤ := by
    intro s hs t ht hst hfin
    exact (hmono hs ht hst).trans_lt hfin
  apply gtCtPersL_jArgument_of_inputs ha hε hA hB hb hdown hbase hstep
  · intro τ hτ hpre
    exact gtCtPersL_jClosed_finite hdev hfill hτ hα
      (restartBound_nonneg (by linarith) hB hb _) hpre
  · exact hopen

/-- Graph node GT-CT-CEXT-O/route-pers-extension: the remaining three analytic
persistence outputs imply the exact persistence input, with an
explicit fixed-restart constant uniform in the truncation time. -/
theorem persistenceTopTwoBound_of_iteration_inputs
    {Λ R α ε A B b : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfill : puncturedTriangle R ⊆ D)
    (hα : 1/2 < α) (hε : 0 < ε) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hbase : ∀ τ ∈ Ioo 0 (2*R), τ ≤ 3*ε → truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b)
    (hstep : ∀ τ ∈ Ioo 0 (2*R), 3*ε < τ → truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal B+ENNReal.ofReal A*truncatedTopTwo α (τ-ε) Ω r φ)
    (hopen : ∀ τ ∈ Ioo 0 (2*R), truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ (2*R), truncatedTopTwo α s Ω r φ < ⊤) :
    PersistenceTopTwoBound α R (fun p => Real.log (Ω p)) r φ := by
  refine ⟨restartBound A B b (Nat.ceil ((2*R)/ε)),restartBound_nonneg (by linarith) hB hb _,?_⟩
  intro τ hτ
  exact (ctxPers_topTwo_of_iteration_inputs (2*R) α ε A B b (by linarith [hdev.1])
    hα hε hA hB hb hdev hfill hbase hstep hopen τ hτ).2

end CriticalCollapse.CextO2
