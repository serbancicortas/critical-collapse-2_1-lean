module

public import CriticalCollapse.Proofs.FrontierW83.NearCentre
public import CriticalCollapse.Proofs.FrontierBNC.Extension
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.BnChainE.LandedTopData
public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart
public import CriticalCollapse.Proofs.BnChainE.JetErrorBridge
public import CriticalCollapse.Proofs.BnChainE.BulkUniformStability
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section

namespace CriticalCollapse.FrontierW85

open Set Filter Topology DoubleNull Geom Elem B0 BnChainA BnChainB BnChainD BnChainE Bnc181 FrontierBP

set_option autoImplicit false

/-- Graph node BND-BULK:
the fixed source background can use the larger absolute H7 coefficient
of D6 in all its exterior estimates. -/
theorem bulkBackgroundCoefficient {n : ℕ} {Λ κ C C' C_I a V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hCC' : C ≤ C')
    (hBg : IsB0Background n Λ κ C C_I a V0 Ω r φ) :
    IsB0Background n Λ κ C' C_I a V0 Ω r φ := by
  obtain ⟨hSol, hMono, hExtPos, hPos, hData, hCI, hC, hInt, hExt⟩ := hBg
  refine ⟨hSol, hMono, hExtPos, hPos, hData, hCI, hC.trans_le hCC', hInt, ?_⟩
  have hUpper {x : ℝ} (hx : 0 ≤ x) : C * x ≤ C' * x :=
    mul_le_mul_of_nonneg_right hCC' hx
  have hLower {x : ℝ} (hx : 0 ≤ x) : C'⁻¹ * x ≤ C⁻¹ * x :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC') hx
  intro p hp
  obtain ⟨hφ₁, hφ₂, hUφ₁, hUφ₂, hVφ, hUVφ, hr, hUr, hVr, hVi, hUr', hUVi,
    hΩ₁, hΩ₂, hUΩ, hVΩ, hUVΩ⟩ := hExt p hp
  exact ⟨(hLower (abs_nonneg _)).trans hφ₁, hφ₂.trans (hUpper (abs_nonneg _)),
    (hLower (by positivity)).trans hUφ₁, hUφ₂.trans (hUpper (by positivity)),
    fun j hj hJ => (hVφ j hj hJ).trans (hUpper (by positivity)),
    fun j hj hJ => (hUVφ j hj hJ).trans (hUpper (by positivity)),
    hr.trans (hUpper (by positivity)), hUr.trans (hUpper (by positivity)),
    hVr.trans (hUpper (by positivity)),
    fun j hj => (hVi j hj).trans (hUpper (by positivity)), hUr'.trans hCC',
    fun j hj hJ => (hUVi j hj hJ).trans (hUpper (by positivity)),
    (hLower (by positivity)).trans hΩ₁, hΩ₂.trans (hUpper (by positivity)),
    hUΩ.trans (hUpper (by positivity)),
    fun j hj hJ => (hVΩ j hj hJ).trans (hUpper (by positivity)),
    fun j hj hJ => (hUVΩ j hj hJ).trans (hUpper (by positivity))⟩

/-- Graph node BND-BULK:
the fixed chart of the retained solutions also carries the standing
background, with the inverse outgoing Jacobian and positive radius slope. -/
theorem bulkCommonTopBackground {n : ℕ} (hn : 1 ≤ n)
    {Λ a c vStar V0 : ℝ} (hac : a < c) (hv : c ≤ vStar)
    (hv0 : vStar < 0) (hV : 0 < V0) {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V0) Ω r φ)
    (hSlope : ∀ p ∈ b0P n a V0, 0 < partialV (b0P n a V0) r p) :
    let H := bnc01CommonCoordinate n vStar
    let G := Function.invFunOn H (Icc (b0VGamma n a) V0)
    let Q := kM a c (H V0)
    let rξ := paperChartField G r
    IsDoubleNullSolution 3 Λ Q (paperChartLapse (Icc a (H V0)) G Ω) rξ
      (paperChartField G φ) ∧ ∀ p ∈ Q, 0 < partialV Q rξ p := by
  intro H G Q rξ
  let K := bndRetainedOldV n a c V0
  obtain ⟨_, hChart⟩ := bndO1_source_chart hn hac hv hv0 hV.le
  have hChart' : IsNullReparam 4 id id H G (Icc a c) (Icc a c)
      (Icc (b0VGamma n a) V0) (Icc a (H V0)) K Q := hChart
  have hSub : K ⊆ b0P n a V0 := fun p hp =>
    ⟨hp.1, hp.2.1.trans_lt (hv.trans_lt hv0), hp.2.2.1, hp.2.2.2⟩
  have hWidth : c < H V0 := by
    have hEq := bnc01_common_centre hn hv0 hv
    rw [← hEq]
    exact (bnc01_common_smooth hn hv0).2.1
      ((b0Vchart_neg (n := n) (hv.trans_lt hv0)).trans hV)
  have hUDQ : UniqueDiffOn ℝ Q := Cext206.bn17_uniqueDiff hac hWidth
  have hUDK : UniqueDiffOn ℝ K := hChart'.symm.uniqueDiffOn_image (by norm_num) hUDQ
  have hOld := Model2.isDoubleNullSolution_mono hSol hSub hUDK
  have hSymm := hChart'.symm
  have hBg : IsDoubleNullSolution 3 Λ Q (paperChartLapse (Icc a (H V0)) G Ω)
      rξ (paperChartField G φ) := by
    apply (isDoubleNullSolution_reparam_iff (k := 3) hSymm
      (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp hOld
    intro p hp
    have hi : derivWithin (id : ℝ → ℝ) (Icc a c) p.1 = 1 :=
      (hasDerivWithinAt_id p.1 _).derivWithin (uniqueDiffOn_Icc hac p.1 (hSymm.sub hp).1)
    have hj := (hSymm.hg.derivWithin_pos (by norm_num : 1 ≤ 4) (hSymm.sub hp).2).ne'
    change Ω (p.1, G p.2) = Ω (p.1, G p.2) * derivWithin G (Icc a (H V0)) p.2 /
      (derivWithin id (Icc a c) p.1 * derivWithin G (Icc a (H V0)) p.2)
    rw [hi, one_mul, mul_div_cancel_right₀ _ hj]
  refine ⟨hBg, ?_⟩
  intro p hp
  have hd := partials_r_of_reparam (k := 3) hSymm (by norm_num) hUDQ
    (hBg.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp
  have hq := (hSymm.mem_image hp).1
  have hSlopeOld := hSlope _ (hSub hq)
  rw [← Model2.partialV_subset hSub hUDK hq
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSub hq)), hd.2] at hSlopeOld
  exact pos_of_mul_pos_right hSlopeOld
    (hSymm.hg.symm.derivWithin_pos (by norm_num : 1 ≤ 4) (hSymm.mem hq).2.2.2).le

/-- Graph node BND-BULK: continuity of the
ordered scalar coordinate jets on the closed domain of a classical field. -/
private theorem scalarJetContinuous {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) :
    ContinuousOn (bnc05Jet D f) D := by
  have hu := Calc.contDiffOn_partialU hD hf
  have hv := Calc.contDiffOn_partialV hD hf
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact hf.continuousOn
  · exact hu.continuousOn
  · exact hv.continuousOn
  · exact (Calc.contDiffOn_partialU hD hu).continuousOn
  · exact (Calc.contDiffOn_partialV hD hu).continuousOn
  · exact (Calc.contDiffOn_partialU hD hv).continuousOn
  · exact (Calc.contDiffOn_partialV hD hv).continuousOn

/-- Graph node BND-BULK: the landed near-centre
scalar-jet supremum controls the actual fifteen-component boundary error.
The moving strip is contained in both domains at every sufficiently late index. -/
theorem bulkNearError {Λ a c H σ δ : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ωe re φe : ℝ × ℝ → ℝ}
    (hShift : ∀ᶠ k in atTop, s k ≤ σ)
    (hWidth : c + δ ≤ H) (hWidthn : ∀ k, c + δ ≤ Hn k)
    (hB : ∀ k, IsDoubleNullSolution 3 Λ (bnc04Domain (a - s k) c (Hn k)) (Ω k) (r k) (φ k))
    (hBe : IsDoubleNullSolution 3 Λ (bnc04Domain (a - σ) c H) Ωe re φe) :
    let D := fun k => bnc04Domain (a - s k) c (Hn k)
    let De := bnc04Domain (a - σ) c H
    let N := fun k => {p : ℝ × ℝ | a - s k ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 + δ}
    Tendsto (fun k => sSup ((fun p =>
      ‖bnc05Jet (D k) (r k) p - bnc05Jet De re p‖ +
      ‖bnc05Jet (D k) (fun q => Real.log (Ω k q)) p -
        bnc05Jet De (fun q => Real.log (Ωe q)) p‖ +
      ‖bnc05Jet (D k) (φ k) p - bnc05Jet De φe p‖) '' N k)) atTop (𝓝 0) →
    ∀ η > 0, ∀ᶠ k in atTop, ∀ p ∈ N k,
      bndJetError (bndJet (D k) (bndField (Ω k) (r k) (φ k)) p)
        (bndJet De (bndField Ωe re φe) p) < η := by
  intro D De N hNear η hη
  let E := fun k p =>
    ‖bnc05Jet (D k) (r k) p - bnc05Jet De re p‖ +
    ‖bnc05Jet (D k) (fun q => Real.log (Ω k q)) p -
      bnc05Jet De (fun q => Real.log (Ωe q)) p‖ +
    ‖bnc05Jet (D k) (φ k) p - bnc05Jet De φe p‖
  have hNear' : Tendsto (fun k => sSup (E k '' N k)) atTop (𝓝 0) := hNear
  filter_upwards [hShift, hNear'.eventually (eventually_lt_nhds (by positivity : 0 < η / 15))]
    with k hk hSmall p hp
  have hm : N k ⊆ D k := fun q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans ((add_le_add_left hq.2.1 δ).trans (hWidthn k))⟩
  have hme : N k ⊆ De := fun q hq =>
    ⟨(sub_le_sub_left hk _).trans hq.1, hq.2.1, hq.2.2.1,
     hq.2.2.2.trans ((add_le_add_left hq.2.1 δ).trans hWidth)⟩
  have hCompact : IsCompact (N k) := by
    have he : N k = (Icc (a-s k) c ×ˢ Icc (a-s k) (c+δ)) ∩
        {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.2 ≤ q.1+δ} := by
      ext q
      exact ⟨fun hq => ⟨⟨⟨hq.1, hq.2.1⟩,
        ⟨hq.1.trans hq.2.2.1, hq.2.2.2.trans (add_le_add_left hq.2.1 δ)⟩⟩, hq.2.2⟩,
        fun hq => ⟨hq.1.1.1, hq.1.1.2, hq.2⟩⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (continuous_fst.add_const δ)))
  have hReg (Q : Set (ℝ × ℝ)) (O R P : ℝ × ℝ → ℝ)
      (hSol : IsDoubleNullSolution 3 Λ Q O R P) :
      ContinuousOn (bnc05Jet Q R) Q ∧
      ContinuousOn (bnc05Jet Q (fun q => Real.log (O q))) Q ∧
      ContinuousOn (bnc05Jet Q P) Q :=
    ⟨scalarJetContinuous hSol.2.1 (hSol.2.2.2.1.of_le (by norm_num)),
      scalarJetContinuous hSol.2.1 (hSol.2.2.1.log (fun q hq => (hSol.2.2.2.2.2.1 q hq).ne')),
      scalarJetContinuous hSol.2.1 hSol.2.2.2.2.1⟩
  obtain ⟨hr, hO, hφ⟩ := hReg _ _ _ _ (hB k)
  obtain ⟨hre, hOe, hφe⟩ := hReg _ _ _ _ hBe
  have hc : ContinuousOn (E k) (N k) :=
    ((((hr.mono hm).sub (hre.mono hme)).norm).add
      (((hO.mono hm).sub (hOe.mono hme)).norm)).add
      (((hφ.mono hm).sub (hφe.mono hme)).norm)
  have hLe : E k p ≤ sSup (E k '' N k) :=
    le_csSup (hCompact.image_of_continuousOn hc).bddAbove (mem_image_of_mem _ hp)
  have hErr := bndBulk_error_of_scalar_jets (B := E k p) (hB k).2.1 hBe.2.1
    ((bndBulk_field_regular (hB k)).of_le (by norm_num))
    ((bndBulk_field_regular hBe).of_le (by norm_num)) (hm hp) (hme hp)
    (by dsimp [E, bndField]; linarith only [
      norm_nonneg (bnc05Jet (D k) (fun q => Real.log (Ω k q)) p -
        bnc05Jet De (fun q => Real.log (Ωe q)) p),
      norm_nonneg (bnc05Jet (D k) (φ k) p - bnc05Jet De φe p)])
    (by dsimp [E, bndField]; linarith only [norm_nonneg (bnc05Jet (D k) (r k) p - bnc05Jet De re p),
      norm_nonneg (bnc05Jet (D k) (φ k) p - bnc05Jet De φe p)])
    (by dsimp [E, bndField]; linarith only [norm_nonneg (bnc05Jet (D k) (r k) p - bnc05Jet De re p),
      norm_nonneg (bnc05Jet (D k) (fun q => Real.log (Ω k q)) p -
        bnc05Jet De (fun q => Real.log (Ωe q)) p)])
  exact hErr.trans_lt (by linarith only [hLe, hSmall])

end CriticalCollapse.FrontierW85
