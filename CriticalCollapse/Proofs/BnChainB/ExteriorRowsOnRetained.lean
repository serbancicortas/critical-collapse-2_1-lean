module

public import CriticalCollapse.Proofs.BnChainB.ExteriorPullbackAgreement
public import CriticalCollapse.Proofs.BnChainB.ExteriorCompactTransfer
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull Elem Geom BnChainA

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₆). Restrict the attached natural
exterior at the retained physical cutoff and read its first-order bounds
in the common polygon. The lapse uses the full polygon's chart Jacobian.
The bounds hold at both edges with the partial derivatives of the polygon. -/
theorem bncdZ_exterior_rows_on_retained
    {a C P B εa : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hP : 0 < P)
    (hB : 1 ≤ B) (hεa : 0 < εa) :
    ∃ M ≥ (1 : ℝ), ∀ {Λ εb ε uIn A Vneg V₀ cut lo hi : ℝ},
      ε ∈ Icc εa εb → -1 < uIn → uIn < uEps ε →
      A < 0 → Vneg < 0 → 0 < cut → cut ≤ V₀ → lo < 0 → 0 < hi →
      ∀ {H Hi F Fi K Ki Γ : ℝ → ℝ},
      IsIncrDiffeoOn 4 H Hi (Icc A V₀) (Icc (H A) (H V₀)) →
      H A = uIn → uEps ε ≤ H 0 →
      IsIncrDiffeoOn 4 F Fi (Icc Vneg V₀) (Icc lo hi) → F 0 = 0 →
      IsIncrDiffeoOn 4 K Ki (Icc A V₀) (Icc (K A) (K V₀)) →
      EqOn Γ K (Icc 0 V₀) →
      let t := uEps ε
      let I := Icc uIn t
      let S := Icc uIn (H cut)
      let J := Icc (H 0) (H cut)
      let D := kM uIn t (H cut)
      let Q := I ×ˢ Icc (0 : ℝ) hi
      let x := F ∘ Hi
      let χ := Γ ∘ Hi
      (∀ z ∈ J, DifferentiableWithinAt ℝ χ S z) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ J,
        |iteratedDerivWithin j x J z| ≤ B) →
      (∀ z ∈ J, B⁻¹ ≤ derivWithin x J z) →
      ∀ {Ω r φ Ωw rw φw : ℝ × ℝ → ℝ},
      let Ωξ := paperChartLapse S χ Ω
      let rξ := paperChartField χ r
      let φξ := paperChartField χ φ
      IsDoubleNullSolution 3 Λ D Ωξ rξ φξ →
      IsDoubleNullSolution 3 Λ Q Ωw rw φw →
      (∀ p ∈ Q,
        Ωw p = paperChartLapse (Icc 0 hi) (K ∘ Fi) Ω p ∧
        rw p = paperChartField (K ∘ Fi) r p ∧
        φw p = paperChartField (K ∘ Fi) φ p) →
      (∀ p ∈ Q, 0 < rw p ∧ C⁻¹*|p.1|^(a+2) ≤ partialV Q rw p ∧
        partialV Q rw p ≤ C*|p.1|^(a+2) ∧ rw p ≤ C*|p.1| ∧
        C⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ C*|p.1|^a ∧
        |partialV Q φw p| ≤ P*|p.1|^(a+1) ∧
        |partialV Q (fun z => Real.log (Ωw z)) p| ≤ P*|p.1|^(a+1)) →
      ∀ p ∈ I ×ˢ J, M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
        |partialV D rξ p|+|partialV D φξ p|+
          |partialV D (fun z => Real.log (Ωξ z)) p| ≤ M := by
  obtain ⟨M,hM,transfer⟩ := bncdZ_compact_exterior_chart ha hC hP hB hεa
  refine ⟨M,hM,?_⟩
  intro Λ εb ε uIn A Vneg V₀ cut lo hi hε huIn hut hA hNeg hCut hCut₀ hlo hhi
    H Hi F Fi K Ki Γ hH hHA ht0 hF hF0 hK hΓ t I S J D Q x χ hχ hJets hLo
    Ω r φ Ωw rw φw Ωξ rξ φξ hSol hSolW hFields hRows
  have h0 : (0 : ℝ) ∈ Icc A V₀ := ⟨hA.le,hCut.le.trans hCut₀⟩
  have hc : cut ∈ Icc A V₀ := ⟨hA.le.trans hCut.le,hCut₀⟩
  have h0' : (0 : ℝ) ∈ Icc Vneg V₀ := ⟨hNeg.le,h0.2⟩
  have hc' : cut ∈ Icc Vneg V₀ := ⟨hNeg.le.trans hCut.le,hCut₀⟩
  have hJ : H 0 < H cut := hH.strictMonoOn h0 hc hCut
  have hw : 0 < F cut := hF0 ▸ hF.strictMonoOn h0' hc' hCut
  obtain ⟨hH',_⟩ := bnasm_native_chart_restrict hH h0 hc hCut
  obtain ⟨hF',_⟩ := bnasm_native_chart_restrict hF h0' hc' hCut
  have hx : IsIncrDiffeoOn 4 x (H ∘ Fi) J (Icc 0 (F cut)) := by
    rw [← hF0]
    exact bnc01_diffeomorphism_comp hH'.symm hF'
  let W := Icc (0 : ℝ) (F cut)
  let Q' := I ×ˢ W
  let T := I ×ˢ J
  have hWI : W ⊆ Icc 0 hi := Icc_subset_Icc_right (hF.mapsTo hc').2
  have hQQ : Q' ⊆ Q := fun p hp => ⟨hp.1,hWI hp.2⟩
  have hQ' : UniqueDiffOn ℝ Q' := (uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hw)
  have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hJ)
  have hTD : T ⊆ D := fun p hp => ⟨hp.1.1,hp.1.2,hp.1.2.trans (ht0.trans hp.2.1),hp.2.2⟩
  have hSol' := Model2.isDoubleNullSolution_mono hSolW hQQ hQ'
  have hRows' (p : ℝ × ℝ) (hp : p ∈ Q') :
      0 < rw p ∧ C⁻¹*|p.1|^(a+2) ≤ partialV Q' rw p ∧
      partialV Q' rw p ≤ C*|p.1|^(a+2) ∧ rw p ≤ C*|p.1| ∧
      C⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ C*|p.1|^a ∧
      |partialV Q' φw p| ≤ P*|p.1|^(a+1) ∧
      |partialV Q' (fun z => Real.log (Ωw z)) p| ≤ P*|p.1|^(a+1) := by
    have hω := hSolW.2.2.1.log (fun q hq => (hSolW.2.2.2.2.2.1 q hq).ne')
    rw [Model2.partialV_subset hQQ hQ' hp
      (hSolW.2.2.2.1.differentiableOn (by norm_num) p (hQQ hp)),
      Model2.partialV_subset hQQ hQ' hp
        (hSolW.2.2.2.2.1.differentiableOn (by norm_num) p (hQQ hp)),
      Model2.partialV_subset hQQ hQ' hp (hω.differentiableOn (by norm_num) p (hQQ hp))]
    exact hRows p (hQQ hp)
  let Ω' := paperChartLapse J x Ωw
  let r' := paperChartField x rw
  let φ' := paperChartField x φw
  have hEqual (p : ℝ × ℝ) (hp : p ∈ T) :
      Ω' p = Ωξ p ∧ r' p = rξ p ∧ φ' p = φξ p := by
    have hχ' : DifferentiableWithinAt ℝ χ (Icc (H A) (H cut)) p.2 := by
      rw [hHA]
      exact hχ p.2 hp.2
    obtain ⟨hz,hΩ,hr,hφ⟩ :=
      bncdZ_exterior_pullback_agreement hA hNeg hCut hCut₀ hlo hhi hH hF hF0 hK hΓ
        (Ω := Ω) (r := r) (φ := φ) p.2 hp.2 hχ' p.1
    obtain ⟨hwΩ,hwr,hwφ⟩ := hFields (p.1,x p.2) ⟨hp.1,hz⟩
    refine ⟨?_,?_,?_⟩
    · change Ωw (p.1,x p.2)*derivWithin x J p.2 =
        Ω (p.1,χ p.2)*derivWithin χ S p.2
      rw [hwΩ]
      dsimp only [S]
      rw [← hHA]
      exact hΩ
    · exact hwr.trans hr
    · exact hwφ.trans hφ
  have hBounds : ∀ p ∈ T, M⁻¹ ≤ Ω' p ∧ Ω' p ≤ M ∧ 0 ≤ r' p ∧ r' p ≤ M ∧
      |partialV T r' p|+|partialV T φ' p|+
        |partialV T (fun z => Real.log (Ω' z)) p| ≤ M :=
    transfer hε huIn hut hw hJ hx hSol' hJets hLo hRows'
  intro p hp
  have hω := hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')
  obtain ⟨ho₁,ho₂,hr₁,hr₂,hjet⟩ := hBounds p hp
  rw [DoubleNull.partialV_congr (fun q hq => (hEqual q hq).2.1) hp,
      DoubleNull.partialV_congr (fun q hq => (hEqual q hq).2.2) hp,
      DoubleNull.partialV_congr (fun q hq => congrArg Real.log (hEqual q hq).1) hp,
      Model2.partialV_subset hTD hT hp
        (hSol.2.2.2.1.differentiableOn (by norm_num) p (hTD hp)),
      Model2.partialV_subset hTD hT hp
        (hSol.2.2.2.2.1.differentiableOn (by norm_num) p (hTD hp)),
      Model2.partialV_subset hTD hT hp (hω.differentiableOn (by norm_num) p (hTD hp))] at hjet
  obtain ⟨hΩ,hr,_⟩ := hEqual p hp
  exact ⟨hΩ ▸ ho₁,hΩ ▸ ho₂,hr ▸ hr₁,hr ▸ hr₂,hjet⟩

end CriticalCollapse.BnChainB
