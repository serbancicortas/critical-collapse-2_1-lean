module

public import CriticalCollapse.Proofs.Riabc272.Constants

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set

/-- The compact parameter set K_n,
written as the image of its closed (c'²,z') parameter rectangle. -/
noncomputable def campaignParameters (n : ℕ) (Λ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1,(4:ℝ)^p.2*|Λ|^(1/p.1))) ''
    (Icc (3/4 : ℝ) (1-1/(2*(n:ℝ))) ×ˢ Icc (-4:ℝ) (-2))

/-- RIA-BC, compactness of K_n:
K_n is compact and consists of admissible parameter pairs. -/
theorem riaBc_campaign_compact {n : ℕ} {Λ : ℝ} (hn : 2 ≤ n) (hΛ : Λ < 0) :
    IsCompact (campaignParameters n Λ) ∧
      campaignParameters n Λ ⊆ {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
  let R := Icc (3/4 : ℝ) (1-1/(2*(n:ℝ))) ×ˢ Icc (-4:ℝ) (-2)
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hΛp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hm : ContinuousOn (fun p : ℝ × ℝ => (p.1,(4:ℝ)^p.2*|Λ|^(1/p.1))) R := by
    have h4 : ContinuousOn (fun p : ℝ × ℝ => (4:ℝ)^p.2) R :=
      continuousOn_const.rpow continuousOn_snd (fun _ _ => Or.inl (by norm_num))
    have hL : ContinuousOn (fun p : ℝ × ℝ => |Λ|^(1/p.1)) R := by
      apply ContinuousOn.rpow continuousOn_const
      · exact continuousOn_const.div continuousOn_fst (fun p hp => by linarith [hp.1.1])
      · intro p hp
        exact Or.inl hΛp.ne'
    exact continuousOn_fst.prodMk (h4.mul hL)
  refine ⟨(isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hm,?_⟩
  rintro p ⟨q,hq,rfl⟩
  refine ⟨hq.1.1,lt_of_le_of_lt hq.1.2 ?_,?_⟩
  · have hden : 0 < 1/(2*(n:ℝ)) := by positivity
    linarith
  · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hΛp _)

/-- RIA-BC, uniformity: on every
compact admissible parameter set there is a common upper bound for C_0,
C_E,C_gamma and one strictly positive lower bound for U_BC. All constants
are chosen before the initial time, artificial cutoff, or solution. -/
theorem riaBc_uniformConstants {Λ : ℝ} (hΛ : Λ < 0) {S : Set (ℝ × ℝ)}
    (hSc : IsCompact S) (hS : S ⊆ {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2}) :
    ∃ C > 0, ∃ U > 0, ∀ p ∈ S,
      radiusConstant Λ p.1 ≤ C ∧ energyConstant Λ p.1 p.2 ≤ C ∧
      gammaConstant Λ p.1 p.2 ≤ C ∧ U ≤ bootstrapThreshold Λ p.1 p.2 := by
  by_cases hne : S.Nonempty
  · obtain ⟨hr,hE,hG⟩ := riaBc_constants_continuous Λ
    obtain ⟨a,ha,hmaxr⟩ := hSc.exists_isMaxOn hne (hr.mono hS)
    obtain ⟨b,hb,hmaxE⟩ := hSc.exists_isMaxOn hne (hE.mono hS)
    obtain ⟨c,hc,hmaxG⟩ := hSc.exists_isMaxOn hne (hG.mono hS)
    obtain ⟨u,hu,hmin⟩ := hSc.exists_isMinOn hne ((riaBc_threshold_continuous hΛ).mono hS)
    let C := max 1 (max (radiusConstant Λ a.1)
      (max (energyConstant Λ b.1 b.2) (gammaConstant Λ c.1 c.2)))
    refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      bootstrapThreshold Λ u.1 u.2,riaBc_threshold_positive hΛ
        (hS hu).1 (hS hu).2.1 (hS hu).2.2,?_⟩
    intro p hp
    refine ⟨(hmaxr hp).trans ?_,(hmaxE hp).trans ?_,(hmaxG hp).trans ?_,hmin hp⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine ⟨1,zero_lt_one,1,zero_lt_one,?_⟩
    intro p hp
    exact (hne ⟨p,hp⟩).elim

/-- RIA-BC, uniform constants on K_n:
C(n,|Lambda|) and U_BC(n,|Lambda|)>0 work simultaneously on K_n. -/
theorem riaBc_campaign_constants {n : ℕ} {Λ : ℝ} (hn : 2 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∀ p ∈ campaignParameters n Λ,
      radiusConstant Λ p.1 ≤ C ∧ energyConstant Λ p.1 p.2 ≤ C ∧
      gammaConstant Λ p.1 p.2 ≤ C ∧ U ≤ bootstrapThreshold Λ p.1 p.2 := by
  obtain ⟨hc,hs⟩ := riaBc_campaign_compact hn hΛ
  exact riaBc_uniformConstants hΛ hc hs

end CriticalCollapse.Riabc272
