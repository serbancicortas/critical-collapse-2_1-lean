module

public import CriticalCollapse.Proofs.Aux219.Existence
public import CriticalCollapse.Proofs.LocRi191.EdgeData
public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section
namespace CriticalCollapse.Data223
open Set C3xCont212 LocRi191 GtCore148 P52gData

/-- Source main-2026-12-04.tex L1951: the ingoing auxiliary datum,
in the source variables `(r, log Omega squared, phi)`. -/
noncomputable def backgroundTrace (Ω2 r φ : ℝ × ℝ → ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (r (u,0), Real.log (Ω2 (u,0)), φ (u,0))

/-- Source main-2026-12-04.tex L1954–1956: the outgoing Taylor datum,
with the radius supplied by the linear radius equation L1958–1964. -/
noncomputable def outgoingTrace (k : ℕ) (cΩ cφ : ℕ → ℝ) (y : ℝ → ℝ)
    (V : ℝ) : ℝ × ℝ × ℝ := (y V, Ode.taylorPoly k cΩ V, Ode.taylorPoly k cφ V)

/-- Graph node P:data-on-v-0-ext (L1954–1956): each Taylor datum takes
its prescribed zeroth coefficient at the common corner. -/
theorem taylorPoly_zero (k : ℕ) (c : ℕ → ℝ) : Ode.taylorPoly k c 0 = c 0 := by
  simpa only [iteratedDeriv_zero] using iteratedTaylor_at_zero k c (Nat.zero_le k)

/-- Graph node P:data-on-v-0-ext (L1951): the background ingoing data
have classical within-edge regularity and satisfy the tangential Ray equation. -/
theorem backgroundTrace_facts {k : ℕ} {Λ a b S : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc (-S) 0) Ω2 r φ) :
    ContDiffOn ℝ k (backgroundTrace Ω2 r φ) (Icc a b) ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun u => r (u,0)) (Icc a b) ∧
    (∀ u ∈ Icc a b, edgeRay (Icc a b) (backgroundTrace Ω2 r φ) u = 0) := by
  have hsu : IsDoubleNullSolution k Λ (uIcc a b ×ˢ uIcc 0 (-S)) Ω2 r φ := by
    simpa only [uIcc_of_le hab.le, uIcc_of_ge (by linarith : -S ≤ 0)] using hs
  obtain ⟨hB, _, hrB, _, hRay, _⟩ :=
    gt23_rectangle_edgeData hab.ne (by linarith : (0 : ℝ) ≠ -S) hsu
  unfold backgroundTrace
  simpa only [uIcc_of_le hab.le] using And.intro hB (And.intro hrB hRay)

/-- Graph node P:data-on-v-0-ext (L1958–1964): the outgoing Taylor data
and any radius solving its ODE satisfy the Ray constraint, using only
within-interval radius derivatives. -/
theorem outgoingTrace_facts {k : ℕ} {T : ℝ} (hT : 0 < T)
    (cΩ cφ : ℕ → ℝ) (y : ℝ → ℝ)
    (hy : ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T))
    (heq : ∀ V ∈ Icc 0 T,
      derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
        deriv (Ode.taylorPoly k cΩ) V * derivWithin y (Icc 0 T) V -
          (deriv (Ode.taylorPoly k cφ) V)^2 * y V) :
    ContDiffOn ℝ k (outgoingTrace k cΩ cφ y) (Icc 0 T) ∧
    (∀ V ∈ Icc 0 T, edgeRay (Icc 0 T) (outgoingTrace k cΩ cφ y) V = 0) := by
  have hpoly (c : ℕ → ℝ) : ContDiffOn ℝ k (Ode.taylorPoly k c) (Icc 0 T) :=
    ((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffOn
  have hd (c : ℕ → ℝ) (V : ℝ) (hV : V ∈ Icc 0 T) :
      derivWithin (Ode.taylorPoly k c) (Icc 0 T) V = deriv (Ode.taylorPoly k c) V :=
    ((Ode.contDiff_taylorPoly k c).differentiable (by simp)).differentiableAt.derivWithin
      (uniqueDiffOn_Icc hT V hV)
  refine ⟨(hy.of_le (by exact_mod_cast Nat.le_succ k)).prodMk
    ((hpoly cΩ).prodMk (hpoly cφ)), ?_⟩
  intro V hV
  simp only [edgeRay, outgoingTrace, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
    hd cΩ V hV, hd cφ V hV, heq V hV]
  ring

/-- Graph node P:data-on-v-0-ext (L1951–1966): the background and Taylor
traces form exactly the completed characteristic datum (DR). Positivity is
separated here only as an intermediate construction lemma; the root export
derives it from the standing H5 and radius-data estimates. -/
theorem rectangleData_of_radius {k : ℕ} {Λ a b S T : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hab : a < b) (hS : 0 < S) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc (-S) 0) Ω2 r φ)
    (cΩ cφ : ℕ → ℝ) (y : ℝ → ℝ)
    (hcΩ : cΩ 0 = Real.log (Ω2 (b,0))) (hcφ : cφ 0 = φ (b,0))
    (hy : ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T)) (hy0 : y 0 = r (b,0))
    (heq : ∀ V ∈ Icc 0 T,
      derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
        deriv (Ode.taylorPoly k cΩ) V * derivWithin y (Icc 0 T) V -
          (deriv (Ode.taylorPoly k cφ) V)^2 * y V)
    (hB : ∀ u ∈ Icc a b, 0 < r (u,0))
    (hL : ∀ V ∈ Icc 0 T, 0 < y V) :
    RectangleData k a b 0 T (backgroundTrace Ω2 r φ) (outgoingTrace k cΩ cφ y) := by
  obtain ⟨hbk, hbr, hbray⟩ := backgroundTrace_facts hab hS hs
  obtain ⟨hlk, hlray⟩ := outgoingTrace_facts hT cΩ cφ y hy heq
  refine ⟨hab, hT, hs.1, hbk, hlk, hbr, hy, hbray, hlray, ?_, hB, hL⟩
  simp only [backgroundTrace, outgoingTrace, taylorPoly_zero, hcΩ, hcφ, hy0]

end CriticalCollapse.Data223
