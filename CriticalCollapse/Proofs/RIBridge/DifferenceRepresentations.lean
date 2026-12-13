module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.NullRestriction
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.DifferenceEnergy

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set DoubleNull NCData RiEps RrChainB

/-- Graph node P:region-i-epsilon-proposition#c2-difference-bootstrap
(L2515–2520): the frozen integral and pointwise differences agree with
the skeleton's differences differentiated on the perturbed domain. -/
theorem regionI_differenceRepresentations
    {c Λ uIn ε : ℝ} {DB : Set (ℝ × ℝ)}
    {r f g re fe ge : ℝ × ℝ → ℝ} (hε : 0 < ε)
    (hDB : UniqueDiffOn ℝ DB)
    (hr : ContDiffOn ℝ 2 r DB) (hf : ContDiffOn ℝ 2 f DB)
    (hg : ContDiffOn ℝ 2 g DB) (hPos : ∀ p ∈ DB, 0 < g p) :
    let t := Elem.uEps ε
    let D := regionIEps uIn t c Λ ε
    D ⊆ DB → UniqueDiffOn ℝ D →
    ContDiffOn ℝ 2 re D → ContDiffOn ℝ 2 fe D → ContDiffOn ℝ 2 ge D →
    ∀ p ∈ D,
      deltaEnergy D (scalarDifference f fe ε) t p =
        (∫ v in p.1..p.2, (partialV D fe (p.1,v) - (1-ε)*partialV DB f (p.1,v))^2) +
        (∫ u in p.1..min p.2 t, (partialU D fe (u,p.2) - (1-ε)*partialU DB f (u,p.2))^2) ∧
      logarithmicGammaDifference g ge ε p =
        Real.log (ge p) - Real.log ((2:ℝ)^(ε*(2-ε)) * (g p)^((1-ε)^2)) ∧
      partialV D (radiusDifference r re) p = partialV D re p - partialV DB r p ∧
      ∀ i : ℕ, i ≤ 2 →
        ((partialV D)^[i] (fun q => ge q - g q)) p =
          ((partialV D)^[i] ge) p - ((partialV DB)^[i] g) p := by
  intro t D hSub hD hre hfe hge p hp
  have radius := Cond.frozenNull_derivatives hSub hD hDB hr (eqOn_refl r D)
  have gamma := Cond.frozenNull_derivatives hSub hD hDB hg (eqOn_refl g D)
  have hD' : regionIEpsSet c Λ uIn ε = D := Cond.frozenRegionIEps_eq c Λ uIn ε
  have hEnergy := Cond.frozenDifferenceEnergy_eq hε (hD'.symm ▸ hSub) (hD'.symm ▸ hD)
    (hf.differentiableOn (by norm_num)) (hD'.symm ▸ hfe.differentiableOn (by norm_num))
    (hD'.symm ▸ hp)
  rw [hD'] at hEnergy
  refine ⟨hEnergy,?_,?_,?_⟩
  · unfold logarithmicGammaDifference
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hPos p (hSub hp)) _).ne',
      Real.log_rpow (by norm_num : (0:ℝ) < 2),Real.log_rpow (hPos p (hSub hp))]
  · unfold radiusDifference
    exact ((Cond.frozenNull_sub hD hre (hr.mono hSub)).2.1 hp).trans
      (congrArg (partialV D re p - ·) (radius.2.1 hp))
  · intro i hi
    interval_cases i
    · rfl
    · exact ((Cond.frozenNull_sub hD hge (hg.mono hSub)).2.1 hp).trans
        (congrArg (partialV D ge p - ·) (gamma.2.1 hp))
    · exact ((Cond.frozenNull_sub hD hge (hg.mono hSub)).2.2.2.2 hp).trans
        (congrArg (partialV D (partialV D ge) p - ·) (gamma.2.2.2.2 hp))

end CriticalCollapse.RIBridge
