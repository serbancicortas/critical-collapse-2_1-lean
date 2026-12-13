module

public import CriticalCollapse.Proofs.BnChainD.LandedTrace
public import CriticalCollapse.Proofs.BnChainD.TraceFromFields
public import CriticalCollapse.Proofs.BnChainE.TopData

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology Elem Bnc181 BnChainD BnChainE

/-- BNC-05#trace for the prescribed background in the common chart.
The estimate holds on the moving top-edge segments and identifies
the trace also at each of the two closed-edge endpoints. -/
theorem bnc05Trace
    {Λ a ε₀ B : ℝ} {εn : ℕ → ℝ} {X : ℝ → ℝ}
    {P : Set (ℝ × ℝ)} {Ωb rb φb : ℝ × ℝ → ℝ}
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ} {g : Fin 3 → ℝ × ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hεn : ∀ k, 0 < εn k) (hε : Tendsto εn atTop (𝓝 ε₀))
    (hX : Tendsto (X ∘ εn) atTop (𝓝 (X ε₀)))
    (ha : a < uEps ε₀) (hWidth : uEps ε₀ < X ε₀) :
    let u := uEps ε₀
    let K := bnc04Domain a u (X ε₀)
    let S := bnc05OpenPolygon a u (X ε₀)
    let D := fun k => bnc04Domain a (uEps (εn k)) (X (εn k))
    let T := fun ε ξ =>
      let t := bndTopData P Ωb rb φb ε ξ
      (![Real.exp t.2.1,t.1,t.2.2] : Fin 3 → ℝ)
    IsDoubleNullSolution 3 Λ P Ωb rb φb →
    (∀ p ∈ P, 0 < partialV P rb p) →
    (∀ ξ ∈ Icc u (X ε₀), (u,ξ) ∈ P) →
    (∀ k, ∀ ξ ∈ Icc (uEps (εn k)) (X (εn k)), (uEps (εn k),ξ) ∈ P) →
    (∀ k j, ContDiffOn ℝ 1 (f k j) (D k)) →
    (∀ j, ContinuousOn (g j) K) →
    (∀ k j, ∀ p ∈ D k, |partialU (D k) (f k j) p| ≤ B) →
    (∀ k j, ∀ ξ ∈ Icc (uEps (εn k)) (X (εn k)), f k j (uEps (εn k),ξ) = T (εn k) ξ j) →
    (∀ j, ∀ p ∈ S, Tendsto (fun k => f k j p) atTop (𝓝 (g j p))) →
    (∀ j, ∀ ξ ∈ Ioo u (X ε₀), ∀ t ∈ Ico a u, ∀ᶠ k in atTop,
      |f k j (t,ξ)-T (εn k) ξ j| ≤ B*|uEps (εn k)-t|) ∧
    ∀ j, ∀ ξ ∈ Icc u (X ε₀), g j (u,ξ) = T ε₀ ξ j := by
  intro u K S D T hBg hSlope hCone hCones hf hg hU hTrace hValue
  have hlu : Tendsto (uEps ∘ εn) atTop (𝓝 u) :=
    (bn01_continuousOn ε₀ hε₀).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hε,Eventually.of_forall hεn⟩)
  have hDataLimit (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Ioo u (X ε₀)) :
      Tendsto (fun k => T (εn k) ξ j) atTop (𝓝 (T ε₀ ξ j)) := by
    have hEdge : ∀ᶠ k in atTop, ξ ∈ Icc (uEps (εn k)) (X (εn k)) := by
      filter_upwards [hlu.eventually (eventually_lt_nhds hξ.1),
        hX.eventually (eventually_gt_nhds hξ.2)] with k h₁ h₂
      exact ⟨h₁.le,h₂.le⟩
    have hp : (u,ξ) ∈ P := hCone ξ ⟨hξ.1.le,hξ.2.le⟩
    have hpLim : Tendsto (fun k => (uEps (εn k),ξ)) atTop (𝓝[P] (u,ξ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlu.prodMk_nhds tendsto_const_nhds,
        hEdge.mono fun k hk => hCones k ξ hk⟩
    have hΩLim := (hBg.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hrLim := (hBg.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hφLim := (hBg.2.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hvLim := ((Calc.contDiffOn_partialV hBg.2.1 hBg.2.2.2.1).continuousOn _ hp).tendsto.comp hpLim
    have h₁ := ((hε.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hε)).mul
      (tendsto_const_nhds (x := Real.log 2)))
    have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub hε
    have h₂ := (hOne.pow 2).mul
      ((hΩLim.log ((hBg.2.2.2.2.2.1 _ hp).ne')).sub (hvLim.log ((hSlope _ hp).ne')))
    fin_cases j
    · exact ((h₁.add h₂).add (hvLim.log ((hSlope _ hp).ne'))).rexp
    · exact hrLim
    · exact hOne.mul hφLim
  have hData₀ (j : Fin 3) : ContinuousOn (fun ξ => T ε₀ ξ j) (Icc u (X ε₀)) := by
    have hparam : Continuous (fun ξ : ℝ => (u,ξ)) := continuous_const.prodMk continuous_id
    have hΩ := hBg.2.2.1.continuousOn.comp hparam.continuousOn hCone
    have hr := hBg.2.2.2.1.continuousOn.comp hparam.continuousOn hCone
    have hφ := hBg.2.2.2.2.1.continuousOn.comp hparam.continuousOn hCone
    have hv := ((Calc.contDiffOn_partialV hBg.2.1 hBg.2.2.2.1).continuousOn.comp
      hparam.continuousOn hCone)
    have hlo := hΩ.log (fun ξ hξ => (hBg.2.2.2.2.2.1 _ (hCone ξ hξ)).ne')
    have hlv := hv.log (fun ξ hξ => (hSlope _ (hCone ξ hξ)).ne')
    fin_cases j
    · exact ((continuousOn_const.add ((hlo.sub hlv).const_mul ((1-ε₀)^2))).add hlv).rexp
    · exact hr
    · exact hφ.const_mul (1-ε₀)
  exact bnc05_trace_of_ambient_fields ha hWidth hlu hX hf hg hU hTrace hValue hDataLimit hData₀

end CriticalCollapse.FrontierBNC
