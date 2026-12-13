module

public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.BnChainB.ForwardFamily

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function CextO

/-- Graph nodes BN-10/BN-04, actual cutoff geometry
(BRANCH-NEGATIVE §3.6, BN-04 L.148). The source lower chart slope
and Vsharp <= kappa*V0/2 put the inverse cutoff strictly inside the
old interval. Positive background radius slope then gives the exact
strict retained-radius inequality used by the forward restriction.
The inverse coordinate and its radius are conclusions. -/
theorem bn04_cutoff_geometry {V₀ Vsharp κ : ℝ} {T R : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hκ : 0 < κ) (hsharp : 0 < Vsharp)
    (hwidth : Vsharp ≤ κ*V₀/2)
    (hT : ContDiffOn ℝ 1 T (Icc 0 V₀)) (hTzero : T 0 = 0)
    (hTp : ∀ x ∈ Icc 0 V₀, κ ≤ derivWithin T (Icc 0 V₀) x)
    (hR : ContDiffOn ℝ 1 R (Icc 0 V₀)) (hRzero : 0 ≤ R 0)
    (hRp : ∀ x ∈ Icc 0 V₀, 0 < derivWithin R (Icc 0 V₀) x) :
    let ξ := invFunOn T (Icc 0 V₀) Vsharp
    ξ ∈ Ioo (0 : ℝ) V₀ ∧ T ξ = Vsharp ∧ R ξ ∈ Ioo (0 : ℝ) (R V₀) := by
  intro ξ
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
    hT (by norm_num) (fun x hx => hκ.trans_le (hTp x hx))
  have hgap := bn10_background_gap hV₀ hT hTp
    (a := 0) (b := V₀) ⟨le_rfl,hV₀.le⟩ ⟨hV₀.le,le_rfl⟩ hV₀.le
  rw [hTzero] at hgap
  have htop : Vsharp < T V₀ := by nlinarith [mul_pos hκ hV₀]
  have himage : T '' Icc 0 V₀ = Icc 0 (T V₀) := by
    rw [hT.continuousOn.image_Icc_of_monotoneOn hV₀.le hd.strictMonoOn.monotoneOn,hTzero]
  have hs : Vsharp ∈ T '' Icc 0 V₀ := by rw [himage]; exact ⟨hsharp.le,htop.le⟩
  have hξ : ξ ∈ Icc 0 V₀ := hd.mapsTo_inv hs
  have heq : T ξ = Vsharp := hd.rightInvOn hs
  have hξpos : 0 < ξ := by
    by_contra hn
    have hz : ξ = 0 := le_antisymm (le_of_not_gt hn) hξ.1
    rw [hz,hTzero] at heq
    linarith
  have hξtop : ξ < V₀ := by
    by_contra hn
    have hz : ξ = V₀ := le_antisymm hξ.2 (le_of_not_gt hn)
    rw [hz] at heq
    linarith
  have hdr := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
    hR (by norm_num) hRp
  exact ⟨⟨hξpos,hξtop⟩,heq,
    ⟨hRzero.trans_lt (hdr.strictMonoOn ⟨le_rfl,hV₀.le⟩ hξ hξpos),
      hdr.strictMonoOn hξ ⟨hV₀.le,le_rfl⟩ hξtop⟩⟩

/-- Graph node BN-04, forward restriction with the inverse-cutoff
geometry discharged (BRANCH-NEGATIVE L.147–152, L.317–326).
The COMPLETE MG-APP predecessor is retained. Source chart comparability
and positive background slope establish the strict cutoff radius;
non-vacuity and the regular-centre model-gauge development then follow
from the landed restriction results. No cutoff-radius membership premise
is supplied. The development has the graph's C2 regularity class. -/
theorem bn04_of_mgApp_with_cutoffs
    {n : ℕ} {Λ V₀ Vsharp : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hV₀ : 0 < V₀) (hsharp : 0 < Vsharp)
    (hMGApp : ∃ εMG : ℝ, 0 < εMG ∧ ∀ ε ∈ Ioo (0 : ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ ε) (Icc 0 (forwardRadius rbg V₀ ε)) ∧
      Elem.dataMass Λ (forwardRadius rbg V₀ ε) (forwardDatum n rbg φbg V₀ ε)
        (forwardRadius rbg V₀ ε) ≤
        1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) ∧
      1-(7/4 : ℝ)/Elem.dataGamma (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) (forwardRadius rbg V₀ ε) < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε) D Ω r φ →
          D = domainOfDependence (forwardRadius rbg V₀ ε)) :
    ∃ εMG : ℝ, 0 < εMG ∧ ∀ ε ∈ Ioo (0 : ℝ) εMG,
      ∀ (tildeV : ℝ → ℝ) (κ : ℝ), 0 < κ → Vsharp ≤ κ*V₀/2 →
      ContDiffOn ℝ 1 tildeV (Icc 0 V₀) → tildeV 0 = 0 →
      (∀ x ∈ Icc 0 V₀, κ ≤ derivWithin tildeV (Icc 0 V₀) x) →
      ContDiffOn ℝ 1 (fun V => rbg (Elem.uEps ε,V)) (Icc 0 V₀) →
      0 ≤ rbg (Elem.uEps ε,0) →
      (∀ x ∈ Icc 0 V₀, 0 < derivWithin (fun V => rbg (Elem.uEps ε,V)) (Icc 0 V₀) x) →
      let Vsharpε := invFunOn tildeV (Icc 0 V₀) Vsharp
      let ρ₀ := rbg (Elem.uEps ε,Vsharpε)
      Vsharpε ∈ Ioo (0 : ℝ) V₀ ∧ tildeV Vsharpε = Vsharp ∧
      ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V₀ ε)
          (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence (forwardRadius rbg V₀ ε)) Ω r φ ∧
        IsDevelopment 2 Λ ρ₀ (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence ρ₀) Ω r φ := by
  obtain ⟨εMG,hεMG,hMG⟩ := hMGApp
  refine ⟨εMG,hεMG,?_⟩
  intro ε hε tildeV κ hκ hwidth hT hTzero hTp hR hRzero hRp Vsharpε ρ₀
  have hg := bn04_cutoff_geometry hV₀ hκ hsharp hwidth hT hTzero hTp hR hRzero hRp
  have hρ : ρ₀ ∈ Ioo (0 : ℝ) (forwardRadius rbg V₀ ε) := hg.2.2
  refine ⟨hg.1,hg.2.1,hρ,?_⟩
  exact bn04_c2_restriction_of_inputs hΛ hε hρ (fun e he =>
    ⟨(hMG e he).1,⟨(hMG e he).2.1,(hMG e he).2.2.1⟩,(hMG e he).2.2.2⟩)

end CriticalCollapse.BnChainB
