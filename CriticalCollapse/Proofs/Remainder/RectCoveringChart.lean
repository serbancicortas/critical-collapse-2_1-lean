module

public import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate
public import CriticalCollapse.Proofs.B0Univ.Wiring
public import CriticalCollapse.Proofs.Prio11.SourceCone
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Remainder
open Set B0

/-- The COV-KAPPA coordinate (COVERING L254–268) and the positive
restriction of the two-sided P66-JAC coordinate (P66-BOOTSTRAP L389–405)
agree, including their within-interval derivatives at the endpoints. -/
theorem exterior_covering_chart_eqOn {D : Set (ℝ × ℝ)}
    {a₀ V₀ lo c ε : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hlo : lo ≤ 0)
    (hExt : regionExt a₀ V₀ ⊆ D)
    (hb : Elem.uEps ε ∈ Ico a₀ 0)
    (hSlice : MapsTo (fun t => (Elem.uEps ε,t)) (Icc lo V₀) D)
    (hr : DifferentiableOn ℝ r D) :
    let F := fun v => ∫ t in (0:ℝ)..v,
      (2*|Elem.uEps ε|^(c^2)/
        (Ω (Elem.uEps ε,t)/derivWithin (fun w => r (Elem.uEps ε,w)) (Icc lo V₀) t))^(ε*(2-ε))
    EqOn F (CovRootB.outgoingCoordinate a₀ V₀ c Ω r ε) (Icc 0 V₀) ∧
    ∀ v ∈ Icc 0 V₀,
      derivWithin F (Icc 0 V₀) v =
        derivWithin (CovRootB.outgoingCoordinate a₀ V₀ c Ω r ε) (Icc 0 V₀) v := by
  intro F
  have hQ : UniqueDiffOn ℝ (regionExt a₀ V₀) := by
    have hEq : regionExt a₀ V₀ = Ico a₀ 0 ×ˢ Icc 0 V₀ :=
      Set.ext fun p => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,
        fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [hEq]
    exact (uniqueDiffOn_Ico a₀ 0).prod (uniqueDiffOn_Icc hV₀)
  have hTrace := Prio11.source_trace_partialV
    (uniqueDiffOn_Icc (hlo.trans_lt hV₀)) hSlice hr
  have hf : EqOn F (CovRootB.outgoingCoordinate a₀ V₀ c Ω r ε) (Icc 0 V₀) := by
    intro v hv
    change (∫ t in (0:ℝ)..v, _) = ∫ t in (0:ℝ)..v, _
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro t ht
    have hp : (Elem.uEps ε,t) ∈ regionExt a₀ V₀ := ⟨hb.1,hb.2,ht.1,ht.2.trans hv.2⟩
    dsimp only
    rw [hTrace t ⟨hlo.trans ht.1,ht.2.trans hv.2⟩,
      ← Model2.partialV_subset hExt hQ hp (hr _ (hExt hp)),div_div_eq_mul_div]
  exact ⟨hf,fun v hv => derivWithin_congr hf (hf hv)⟩

/-- Graph node COV-KAPPA on the exterior restriction of the actual
two-sided chart. The original source-limit background fixes the uniform
coefficient; the negative endpoint only describes the outgoing slice. -/
theorem exterior_covering_bounds_on_source_limit
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ a₀ V₀ : ℝ, |a₀| ≤ U → a₀ < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ (B : P51x289.ExteriorBackground 3 n Λ κ C_H a₀)
      (L : P51x289.ExteriorAuxiliaryFamily B V₀)
      (Ω r φ : ℝ × ℝ → ℝ),
    P51x289.localCkLimit 3 a₀ V₀ L.lapse Ω →
    P51x289.localCkLimit 4 a₀ V₀ L.radius r →
    P51x289.localCkLimit 3 a₀ V₀ L.scalar φ →
    ∀ (D : Set (ℝ × ℝ)), regionExt a₀ V₀ ⊆ D →
      DifferentiableOn ℝ r D →
    ∀ ε ∈ Ioc 0 (min 1 (Elem.eps1 a₀)),
    ∀ lo ≤ 0, Elem.uEps ε ∈ Ico a₀ 0 →
      MapsTo (fun t => (Elem.uEps ε,t)) (Icc lo V₀) D →
    let F := fun v => ∫ t in (0:ℝ)..v,
      (2*|Elem.uEps ε|^(Elem.b0c n^2)/
        (Ω (Elem.uEps ε,t)/derivWithin (fun w => r (Elem.uEps ε,w)) (Icc lo V₀) t))^(ε*(2-ε))
    ∀ v ∈ Icc 0 V₀,
      min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(Elem.b0c n ^ 2 + 2)) ≤
        derivWithin F (Icc 0 V₀) v ∧
      derivWithin F (Icc 0 V₀) v ≤
        max 1 (2 * κ * CE) * (2 : ℝ) ^ (-(Elem.b0c n ^ 2 + 2)) := by
  obtain ⟨U,Vstar,CE,hU,hVstar,hCE,H⟩ :=
    B0Univ.covKappa_on_any_source_limit n hn Λ κ C_H hΛ hκ hCH
  refine ⟨U,Vstar,CE,hU,hVstar,hCE,?_⟩
  intro a₀ V₀ ha ha₀ hV₀ hV B L Ω r φ hΩ hr hφ D hExt hd ε hε lo hlo hb hSlice F v hv
  have hEq := (exterior_covering_chart_eqOn (Ω := Ω) (c := Elem.b0c n)
    hV₀ hlo hExt hb hSlice hd).2 v hv
  rw [show derivWithin F (Icc 0 V₀) v = _ from hEq]
  exact H a₀ V₀ ha ha₀ hV₀ hV B L Ω r φ hΩ hr hφ ε hε v hv

end CriticalCollapse.Remainder
