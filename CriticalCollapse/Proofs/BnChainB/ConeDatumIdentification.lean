module

public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Elem.DataMass
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function CextO

/-- Graph node BN-04/route-mgthm, datum identification helper
(148–149): a radial datum with the prescribed
trace on the entire physical cone agrees with the actual chosen-inverse
forward datum, including both area-radius endpoints. Continuity and the
centre value supply every inverse preimage by the intermediate value theorem.
No injectivity or regularity of the selected inverse is assumed. -/
theorem bn04_forwardDatum_eqOn
    {n : ℕ} {V0 ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hV0 : 0 < V0)
    (hr : ContinuousOn (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hzero : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (htrace : ∀ V ∈ forwardConeInterval n V0 ε,
      ψ (rbg (Elem.uEps ε,V)) = (1-ε)*φbg (Elem.uEps ε,V)) :
    EqOn (forwardDatum n rbg φbg V0 ε) ψ (Icc 0 (forwardRadius rbg V0 ε)) := by
  have horder : -|Elem.uEps ε|^(1/(2*(n:ℝ))) ≤ V0 :=
    (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)).trans hV0.le
  intro ρ hρ
  have hpre : ∃ V ∈ forwardConeInterval n V0 ε, rbg (Elem.uEps ε,V) = ρ := by
    apply intermediate_value_Icc horder hr
    exact ⟨by rw [hzero]; exact hρ.1,hρ.2⟩
  have hmem := invFunOn_mem hpre
  have heq := invFunOn_eq hpre
  change (1-ε)*φbg (Elem.uEps ε,invFunOn (fun V => rbg (Elem.uEps ε,V))
    (forwardConeInterval n V0 ε) ρ) = ψ ρ
  exact (htrace _ hmem).symm.trans (congrArg ψ heq)

/-- Graph node BN-04/route-mgthm, data-mass identification helper
(148–149): equality
of scalar data on their original closed area interval gives equality of
the forced lapse, gamma and mass at every radius. All derivatives remain
within that same interval, including at zero and the far endpoint. -/
theorem bn04_dataMass_eqOn {Λ R : ℝ} {d ψ : ℝ → ℝ}
    (hdata : EqOn d ψ (Icc 0 R)) :
    ∀ ρ ∈ Icc 0 R,
      Elem.dataOmega2 R d ρ = Elem.dataOmega2 R ψ ρ ∧
      Elem.dataGamma R d ρ = Elem.dataGamma R ψ ρ ∧
      Elem.dataMass Λ R d ρ = Elem.dataMass Λ R ψ ρ := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 R) :
      derivWithin d (Icc 0 R) x = derivWithin ψ (Icc 0 R) x :=
    derivWithin_congr hdata (hdata hx)
  have hΩ (ρ : ℝ) (hρ : ρ ∈ Icc 0 R) :
      Elem.dataOmega2 R d ρ = Elem.dataOmega2 R ψ ρ := by
    unfold Elem.dataOmega2
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hρ.1] at hx
    dsimp only
    rw [hd x ⟨hx.1,hx.2.trans hρ.2⟩]
  intro ρ hρ
  refine ⟨hΩ ρ hρ,?_,?_⟩
  · unfold Elem.dataGamma
    rw [hΩ ρ hρ]
  · have hI : (∫ x in (0:ℝ)..ρ, Elem.dataOmega2 R d x*x) =
        ∫ x in (0:ℝ)..ρ, Elem.dataOmega2 R ψ x*x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hρ.1] at hx
      dsimp only
      rw [hΩ x ⟨hx.1,hx.2.trans hρ.2⟩]
    unfold Elem.dataMass
    rw [hΩ ρ hρ,hI]

end CriticalCollapse.BnChainB
