module

public import CriticalCollapse.Proofs.Skel.BG_CEPS_JQ
public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.Skel.O2_J2
public import CriticalCollapse.Proofs.CondO2_J2.Boundary
public import CriticalCollapse.Proofs.CondO2_J2.Geometry
import CriticalCollapse.Proofs.CondO2_J2.Endpoint
import CriticalCollapse.Proofs.O2Chain.BackgroundCurveEstimate
import CriticalCollapse.Proofs.FrontierRIE.LogLapseBoundary

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology MeasureTheory B0 B0x287 Elem NCData O2Chain

set_option autoImplicit false

/-- The quantitative clauses on the audited fields, including the initial
endpoint. The cutoffs in `o2J2_matching_cutoffs` supply the background geometry. -/
theorem o2J2_matching_estimates
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 ε Cbg Cri loss : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0) (hε : 0 ≤ ε) (hε1 : ε < 1)
    {Ωb rb φb Ωe re φe : ℝ × ℝ → ℝ} {De : Set (ℝ × ℝ)}
    (hBarred : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hCbg : 0 < Cbg) (hCri : 0 < Cri) (hloss : 0 ≤ loss) :
    let c := b0c n
    let d := cEps c ε
    let D := b0D uIn
    let Ω := paperLapse n Ωb
    let r := rb ∘ toUV n
    let p := fun u => (u, vCurve d Λ u)
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    let α := alphaC c
    let β := 2 - α - loss
    let C := 9 * (Cbg + Cri) + 9 * (Cbg + Cri) / β
    let ΔJ2 := fun u => boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u
    0 < β → |uIn| ≤ 1 → uIn < uEps ε → uEps ε < 0 →
    (∀ u ∈ Icc uIn (uEps ε), p u ∈ D) →
    (∀ u ∈ Ioc uIn (uEps ε), p u ∈ interior D) →
    (∀ u ∈ Icc uIn (uEps ε), p u ∈ De) →
    (∀ u ∈ Icc uIn (uEps ε), 0 < partialV De re (p u)) →
    (∀ u ∈ Icc uIn (uEps ε),
      abs (partialV D (fun q => Real.log (γ q)) (p u) - c ^ 2 / |(p u).2|) ≤
        Cbg * |u| ^ (2 - α) / |(p u).2| ∧ 1 / 4 ≤ partialV D r (p u)) →
    (∀ u ∈ Icc uIn (uEps ε),
      |partialV De δℓ (p u)| ≤ Cri * ε * |u| ^ β / |(p u).2|) →
    0 < C ∧ (∀ u ∈ Icc uIn (uEps ε), |ΔJ2 u| ≤ C * ε * |u| ^ (1 - α - loss)) ∧
      ∀ a b : ℝ, uIn ≤ a → a ≤ b → b ≤ uEps ε →
        (∫ u in a..b, |ΔJ2 u|) ≤ C * ε * |a| ^ β := by
  intro c d D Ω r p γ γe δℓ α β C ΔJ2 hβ hu1 hub hneg hD hInt hDe hre hBg hRi
  have hSol := GtMisc.gt19_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn hV0 hBarred).1
  have hc := b0Par_c_sq n hn
  have hgap := o2J2_positiveGap n hn c hc
  have hc0 : 0 < c ^ 2 := by linarith [hgap.1]
  have hCsum : 0 < Cbg + Cri := add_pos hCbg hCri
  have hCbg' : Cbg ≤ Cbg + Cri := le_add_of_nonneg_right hCri.le
  have hCri' : Cri ≤ Cbg + Cri := le_add_of_nonneg_left hCbg.le
  have hCpoint : 9 * (Cbg + Cri) ≤ C :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hβ.le)
  have hCint : 9 * (Cbg + Cri) / β ≤ C := le_add_of_nonneg_left (by positivity)
  have hr (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : partialV D r (p u) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (hBg u hu).2).ne'
  obtain ⟨_, hpoint, hint⟩ := o2J2_twoDomain_estimates (c := c) (ε := ε)
    hSol hSole hΛ hc0 hgap.2.1.le hε hε1 hub hneg hu1 hCsum.le hloss hβ
    hD hInt hDe hr (fun u hu => (hre u hu).ne')
    (fun u hu => (hBg u hu).1.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCbg' (by positivity))
        (abs_nonneg _)))
    (fun u hu => (hRi u ⟨hu.1.le, hu.2⟩).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCri' hε) (by positivity))
        (abs_nonneg _)))
  refine ⟨(show 0 < 9 * (Cbg + Cri) by positivity).trans_le hCpoint, ?_, ?_⟩
  · intro u hu
    exact (hpoint u hu).trans (by gcongr)
  · intro a b ha hab hb
    exact (hint a b ha hab hb).trans (by gcongr)

/-- RR-O2 §3 on the closed matching interval, with the log difference
differentiated within the intersection of its two solution domains. -/
theorem o2J2_matching_common_domain_identities
    {Λ c ε uIn : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    (hab : uIn < uEps ε)
    {De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hSub : RrChainC.firstStrip c Λ uIn ε ⊆ De) :
    let D := b0D uIn
    let d := cEps c ε
    let vc := vCurve d Λ
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let B := fun u => partialV D (fun q => Real.log (γ q)) (u, vc u) - c ^ 2 / |vc u|
    let Be := fun u => partialV De (fun q => Real.log (γe q)) (u, vc u) - d ^ 2 / |vc u|
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    (∀ u ∈ Icc uIn (uEps ε), (u, vc u) ∈ D) →
    (∀ u ∈ Ioc uIn (uEps ε), (u, vc u) ∈ interior D) →
    (∀ u ∈ Icc uIn (uEps ε), partialV D r (u, vc u) ≠ 0) →
    (∀ u ∈ Icc uIn (uEps ε), partialV De re (u, vc u) ≠ 0) →
    ∀ u ∈ Icc uIn (uEps ε),
      Be u - B u = partialV (D ∩ De) δℓ (u, vc u) - ε * (2 - ε) * B u ∧
      boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u =
        -(d ^ 2 + 2) * (|vc u| / |u|) *
          (partialV (D ∩ De) δℓ (u, vc u) - ε * (2 - ε) * B u) := by
  intro D d vc γ γe B Be δℓ hD hInt hr hre u hu
  have hDe := hSub (o2J2_curve_mem_firstStrip hΛ hε hd hu)
  have hBracket : Be u - B u = partialV (D ∩ De) δℓ (u, vc u) - ε * (2 - ε) * B u := by
    rcases hu.1.eq_or_lt with rfl | hLater
    · obtain ⟨hw, hseg⟩ := o2J2_initial_outgoing_segment hΛ hd hab (uEps_neg hε)
        (hD uIn hu) (hD (uEps ε) ⟨hab.le, le_rfl⟩) hSub
      exact o2J2_bracket_on_common_segment (c := c) (ε := ε)
        hSol hSole (hD uIn hu) hDe (hr uIn hu) (hre uIn hu) hw hseg
    · have hp := hInt u ⟨hLater, hu.2⟩
      rw [o2J2_partialV_inter_eq_of_mem_nhdsWithin δℓ
        (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hp))]
      exact o2J2_bracket_of_background_interior hSol hSole hp hDe (hr u hu) (hre u hu)
  exact ⟨hBracket, o2J2_boundary_of_bracket hBracket⟩

private theorem logLapsePartialV_continuousOn_curve
    {Λ d a b : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hp : ContinuousOn (fun u => (u, vCurve d Λ u)) (Icc a b))
    (hD : ∀ u ∈ Icc a b, (u, vCurve d Λ u) ∈ D)
    (hr : ∀ u ∈ Icc a b, partialV D r (u, vCurve d Λ u) ≠ 0) :
    ContinuousOn (fun u => partialV D (fun p => Real.log (Model2.renormLapse D Ω r p))
      (u, vCurve d Λ u)) (Icc a b) := by
  have hrad := hSol.2.2.2.1.continuousOn.comp hp hD
  have hradV := (DoubleNull.contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hp hD
  have hφV := (DoubleNull.contDiffOn_partialV (n := 1)
    hSol.2.2.2.2.1 hSol.2.1).continuousOn.comp hp hD
  exact ((hrad.mul (hφV.pow 2)).div hradV hr).congr
    (fun u hu => Ident.pDvLogGamma_fst hSol (hD u hu) (hr u hu))

/-- The derivative within the domain intersection is the continuous extension
of the printed derivative along the matching curve. At the initial cone it
is the right-hand limit of the printed derivative. -/
theorem o2J2_matching_derivative_trace
    {Λ c ε uIn : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    (hab : uIn < uEps ε)
    {De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hSub : RrChainC.firstStrip c Λ uIn ε ⊆ De) :
    let D := b0D uIn
    let vc := vCurve (cEps c ε) Λ
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    (∀ u ∈ Icc uIn (uEps ε), (u, vc u) ∈ D) →
    (∀ u ∈ Ioc uIn (uEps ε), (u, vc u) ∈ interior D) →
    (∀ u ∈ Icc uIn (uEps ε), partialV D r (u, vc u) ≠ 0) →
    (∀ u ∈ Icc uIn (uEps ε), partialV De re (u, vc u) ≠ 0) →
    let common := fun u => partialV (D ∩ De) δℓ (u, vc u)
    let printed := fun u => partialV De δℓ (u, vc u)
    ContinuousOn common (Icc uIn (uEps ε)) ∧
      EqOn common printed (Ioc uIn (uEps ε)) ∧
      Tendsto printed (𝓝[>] uIn) (𝓝 (common uIn)) := by
  intro D vc γ γe δℓ hD hInt hr hre common printed
  let p := fun u => (u, vc u)
  have hp : ContinuousOn p (Icc uIn (uEps ε)) :=
    (continuous_id.prodMk (o2J2_vCurve_continuous (Λ := Λ) hd)).continuousOn
  have hDe (u : ℝ) (hs : u ∈ Icc uIn (uEps ε)) : p u ∈ De :=
    hSub (o2J2_curve_mem_firstStrip hΛ hε hd hs)
  have hLog := logLapsePartialV_continuousOn_curve hSol hp hD hr
  have hLoge := logLapsePartialV_continuousOn_curve hSole hp hDe hre
  have hCont : ContinuousOn common (Icc uIn (uEps ε)) := by
    apply (hLoge.sub (hLog.const_mul ((1 - ε) ^ 2))).congr
    intro u hs
    have h := (o2J2_matching_common_domain_identities hΛ hε hd hab
      hSol hSole hSub hD hInt hr hre u hs).1
    dsimp only at h
    change partialV (D ∩ De) δℓ (p u) = _
    rw [show (cEps c ε) ^ 2 = (1 - ε) ^ 2 * c ^ 2 by unfold cEps; ring, mul_div_assoc] at h
    dsimp only [p, vc, γ, γe, D, δℓ, Pi.sub_apply]
    linear_combination -h
  have hEq : EqOn common printed (Ioc uIn (uEps ε)) := by
    intro u hu
    exact o2J2_partialV_inter_eq_of_mem_nhdsWithin δℓ
      (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp (hInt u hu)))
  refine ⟨hCont, hEq, ?_⟩
  rw [← nhdsWithin_Ioc_eq_nhdsGT hab]
  have hIoc : Ioc uIn (uEps ε) ⊆ Icc uIn (uEps ε) := fun _ hu => ⟨hu.1.le, hu.2⟩
  exact Tendsto.congr' (eventually_nhdsWithin_of_forall hEq)
    ((hCont uIn ⟨le_rfl, hab.le⟩).mono hIoc).tendsto

/-- The RI-ℓ1 bound for the printed derivative on `Ioc` gives the
same bound for the continuous extension on the closed matching interval. -/
theorem o2J2_matching_common_domain_derivative
    {Λ c ε uIn C β : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    (hab : uIn < uEps ε)
    {De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hSub : RrChainC.firstStrip c Λ uIn ε ⊆ De) :
    let D := b0D uIn
    let vc := vCurve (cEps c ε) Λ
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    (∀ u ∈ Icc uIn (uEps ε), (u, vc u) ∈ D) →
    (∀ u ∈ Ioc uIn (uEps ε), (u, vc u) ∈ interior D) →
    (∀ u ∈ Icc uIn (uEps ε), partialV D r (u, vc u) ≠ 0) →
    (∀ u ∈ Icc uIn (uEps ε), partialV De re (u, vc u) ≠ 0) →
    (∀ u ∈ Ioc uIn (uEps ε), |partialV De δℓ (u, vc u)| ≤ C * ε * |u| ^ β / |vc u|) →
    ContinuousOn (fun u => partialV (D ∩ De) δℓ (u, vc u)) (Icc uIn (uEps ε)) ∧
      ∀ u ∈ Icc uIn (uEps ε), |partialV (D ∩ De) δℓ (u, vc u)| ≤ C * ε * |u| ^ β / |vc u| := by
  intro D vc γ γe δℓ hD hInt hr hre hBound
  obtain ⟨hCont, hEq, _⟩ :=
    o2J2_matching_derivative_trace hΛ hε hd hab hSol hSole hSub hD hInt hr hre
  have hu (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : u < 0 := hu.2.trans_lt (uEps_neg hε)
  have hvc : ContinuousOn vc (Icc uIn (uEps ε)) :=
    (o2J2_vCurve_continuous (Λ := Λ) hd).continuousOn
  have hv (u : ℝ) (hs : u ∈ Icc uIn (uEps ε)) : |vc u| ≠ 0 := by
    change |vCurve (cEps c ε) Λ u| ≠ 0
    rw [Riid288.vCurve_eq hd, abs_neg]
    exact abs_ne_zero.mpr (mul_ne_zero (Riid288.curveK_pos _ hΛ).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr (hu u hs).ne) _).ne')
  have hWeight : ContinuousOn (fun u => C * ε * |u| ^ β / |vc u|) (Icc uIn (uEps ε)) :=
    ((continuousOn_id.abs.rpow_const (fun u hs => Or.inl (abs_ne_zero.mpr (hu u hs).ne))).const_mul
      (C * ε)).div hvc.abs hv
  have hIoc : Ioc uIn (uEps ε) ⊆ Icc uIn (uEps ε) := fun _ hs => ⟨hs.1.le, hs.2⟩
  refine ⟨hCont, fun u hs => ?_⟩
  have hClosure : u ∈ closure (Ioc uIn (uEps ε)) := by rwa [closure_Ioc hab.ne]
  have : (𝓝[Ioc uIn (uEps ε)] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  apply le_of_tendsto_of_tendsto ((hCont.abs u hs).mono hIoc) ((hWeight u hs).mono hIoc)
  apply eventually_nhdsWithin_of_forall
  intro s hs
  change |partialV (D ∩ De) δℓ (s, vc s)| ≤ C * ε * |s| ^ β / |vc s|
  exact (congrArg abs (hEq hs)).trans_le (hBound s hs)

/-- The printed identities after the initial cone and the estimates on the
closed matching interval, using the local bounds in `Skel.O2_J2`. -/
theorem o2J2_matching : Skel.O2_J2 := by
  intro n hn Λ hΛ Cbg K hCbg hK c α
  have hc := b0Par_c_sq n hn
  obtain ⟨η₀, hη₀, hηgap, hExponent⟩ := o2Mj_chooseExponentCutoff n hn c K hc
  have hgap := o2J2_positiveGap n hn c hc
  have hc₀ : 0 < c ^ 2 := lt_of_lt_of_le (by norm_num) hgap.1
  have hcne : c ≠ 0 := by
    intro h
    simp [h] at hc₀
  obtain ⟨U, hU, E, hE, hEhalf, hGeometry⟩ := o2J2_matching_cutoffs hcne hΛ
  refine ⟨η₀, hη₀, hηgap, ?_⟩
  intro η hη θ Cri hCri
  let β := 2 - α - K * θ
  have hMargin : β ≥ 3 * (2 - α) / 4 := by
    change 2 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ))) ≥
      3 * (2 - c ^ 2 * (c ^ 2 + 1)) / 4
    linarith [(hExponent η hη).2]
  have hβ : 0 < β := lt_of_lt_of_le (by
    change 0 < 3 * (2 - c ^ 2 * (c ^ 2 + 1)) / 4
    exact div_pos (mul_pos (by norm_num) hgap.2.2) (by norm_num)) hMargin
  have hθ : 0 ≤ θ := div_nonneg hη.1.le (by positivity)
  let C := 9 * (Cbg + Cri) + 9 * (Cbg + Cri) / β
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, hU, E, hE, C, hC, hMargin, ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hBarred _hCenter ε hε
    d S D Ω r γ vc De Ωe re φe hSub hSole _T _hPast _hCurve γe B Be δℓ ΔJ2 hre hBg hRi
  obtain ⟨huAbs, hab, hb, hD, hInterior⟩ := hGeometry uIn huIn ε hε
  have hε₁ : ε < 1 := ((hε.2.trans_le (min_le_left _ _)).trans_le hEhalf).trans (by norm_num)
  have hd : 0 < d ^ 2 := by
    change 0 < ((1 - ε) * c) ^ 2
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hε₁)) hc₀
  have hDe (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : (u, vc u) ∈ De :=
    hSub (o2J2_curve_mem_firstStrip hΛ hε.1 hd hu)
  have hBgR (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      1 / 4 ≤ partialV D r (u, vc u) := (hBg u hu).2.2.2.1.1
  obtain ⟨_, hPoint, hIntegral⟩ := o2J2_matching_estimates hn hΛ huIn.2 hV0
    hε.1.le hε₁ hBarred hSole hCbg hCri (mul_nonneg hK hθ)
    hβ huAbs hab hb hD hInterior hDe hre (fun u hu => ⟨(hBg u hu).1, hBgR u hu⟩) hRi
  refine ⟨?_, hIntegral⟩
  intro u hu
  refine ⟨?_, hPoint u hu⟩
  intro hLater
  have hSol := GtMisc.gt19_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hBarred).1
  have hr : partialV D r (u, vc u) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (hBgR u hu)).ne'
  have hBracket : Be u - B u = partialV De δℓ (u, vc u) - ε * (2 - ε) * B u :=
    o2J2_bracket_of_background_interior hSol hSole (hInterior u ⟨hLater, hu.2⟩)
      (hDe u hu) hr (hre u hu).ne'
  exact ⟨hBracket, o2J2_boundary_of_bracket hBracket⟩

set_option linter.unusedVariables false in
/-- The audited conditional interface for O2-J2. The target supplies the two
local estimates used in the proof. -/
theorem O2_J2_of_skel (h_BG_CEPS_JQ : Skel.BG_CEPS_JQ) (h_O2_ID : Skel.O2_ID) :
    Skel.O2_J2 := o2J2_matching

end CriticalCollapse.Cond
