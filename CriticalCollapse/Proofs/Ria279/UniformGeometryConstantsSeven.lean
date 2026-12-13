module

public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Riabc272

/-- Graph node RR-63A-U, geometric coefficient scope
(RR-63A-CLOSE L103–142): the explicit preliminary radius, energy and
gamma coefficients, including C0 K^(-c^2), have one common bound on
the compact parameter box and a common positive source cutoff. -/
theorem rr63aU_geometryConstants7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∀ p ∈ campaignParameters n Λ,
      radiusConstant Λ p.1 ≤ C ∧ energyConstant Λ p.1 p.2 ≤ C ∧
      gammaConstant Λ p.1 p.2 ≤ C ∧ radiusConstant Λ p.1*p.2^(-p.1) ≤ C ∧
      U ≤ bootstrapThreshold Λ p.1 p.2 := by
  obtain ⟨C,hC,U,hU,H⟩ := riaBc_campaign_constants (by omega : 2 ≤ n) hΛ
  obtain ⟨hSc,hSA⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hΛ
  let S := campaignParameters n Λ
  let B := fun p : ℝ × ℝ => radiusConstant Λ p.1*p.2^(-p.1)
  have hBc : ContinuousOn B S := by
    apply ((riaBc_constants_continuous Λ).1.mono hSA).mul
    exact continuousOn_snd.rpow continuousOn_fst.neg (fun p hp => Or.inl (hSA hp).2.2.ne')
  by_cases hne : S.Nonempty
  · obtain ⟨p0,hp0,hmax⟩ := hSc.exists_isMaxOn hne hBc
    let Q := max C (B p0)
    refine ⟨Q,lt_of_lt_of_le hC (le_max_left _ _),U,hU,?_⟩
    intro p hp
    obtain ⟨hR,hE,hG,hT⟩ := H p hp
    exact ⟨hR.trans (le_max_left _ _),hE.trans (le_max_left _ _),hG.trans (le_max_left _ _),
      (hmax hp).trans (le_max_right _ _),hT⟩
  · exact ⟨C,hC,U,hU,fun p hp => (hne ⟨p,hp⟩).elim⟩

end CriticalCollapse.Ria279
