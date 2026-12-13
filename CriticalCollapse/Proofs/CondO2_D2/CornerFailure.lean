module

public import CriticalCollapse.Proofs.CondO2_D2.Corner
public import CriticalCollapse.Proofs.CondO2_D2.CornerJets
public import CriticalCollapse.Proofs.O2Chain.D2RadialReparam

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set Filter B0 Elem NCData O2Chain
open scoped Topology

set_option autoImplicit false

private theorem transportValues_restrict {Λ : ℝ} {A S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ A Ω r φ)
    (hS : UniqueDiffOn ℝ S) (hsub : S ⊆ A) (hv : ∀ p ∈ A, partialV A r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    bondiRadial S r (bondiRadial S r φ) p = bondiRadial A r (bondiRadial A r φ) p ∧
    bondiSecondCoefficient Λ S Ω r p = bondiSecondCoefficient Λ A Ω r p ∧
    bondiSecondSource Λ S Ω r φ p = bondiSecondSource Λ A Ω r φ p := by
  have hr := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have ru := Model2.partialU_subset hsub hS hp (hr.differentiableOn (by decide) p (hsub hp))
  have rv := Model2.partialV_subset hsub hS hp (hr.differentiableOn (by decide) p (hsub hp))
  have φu := Model2.partialU_subset hsub hS hp (hφ.differentiableOn (by decide) p (hsub hp))
  have φv := Model2.partialV_subset hsub hS hp (hφ.differentiableOn (by decide) p (hsub hp))
  exact ⟨o2D2_secondRadial_restrict hSol.2.1 hS hsub (hr.of_le (by decide))
    (hφ.of_le (by decide)) hv hp,
    by simp only [bondiSecondCoefficient, Model2.renormLapse, ru, rv],
    by simp only [bondiSecondSource, bondiRadial, Model2.renormLapse, ru, rv, φu, φv]⟩

private theorem transportValues_continuousWithinAt {Λ : ℝ} {A : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ A Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ A) (hr : 0 < r p) (hv : 0 < partialV A r p) :
    ContinuousWithinAt (bondiRadial A r (bondiRadial A r φ)) A p ∧
    ContinuousWithinAt (bondiSecondCoefficient Λ A Ω r) A p ∧
    ContinuousWithinAt (bondiSecondSource Λ A Ω r φ) A p := by
  obtain ⟨O, hO, hsub, hpos⟩ := positivePatch hSol (singleton_subset_iff.mpr hp)
    (S := {p}) (by simpa only [mem_singleton_iff, forall_eq] using And.intro hr hv)
  have hpO := hsub (mem_singleton p)
  obtain ⟨hΘ, hP, hF⟩ := o2D2_transportRegularity_local hSol hO
    (fun q hq => (hpos q hq).1.ne') (fun q hq => (hpos q hq).2.ne')
  have hnear := inter_mem_nhdsWithin A (hO.mem_nhds hpO.2)
  exact ⟨(hΘ.continuousOn p hpO).mono_of_mem_nhdsWithin hnear,
    (hP p hpO).mono_of_mem_nhdsWithin hnear, (hF p hpO).mono_of_mem_nhdsWithin hnear⟩

/-- A genuine perturbation matches the corner jets and violates the ambient
transport identity on every sufficiently nearby initial matching point.
The chart factor is the ratio of the two positive outgoing Jacobians. -/
theorem exists_matchedRectangle_with_initialEdgeFailure
    {c Λ ε w k : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hε : ε ∈ Ioo (0 : ℝ) 1) (hd : 0 < (cEps c ε) ^ 2) (hk : 0 < k)
    (hSol : IsDoubleNullSolution 3 Λ (b0D w) Ω r φ)
    (hv : ∀ p ∈ b0D w, 0 < partialV (b0D w) r p) :
    let t := uEps ε
    let vc := vCurve (cEps c ε) Λ
    let A := b0D w
    let p₀ := (t, vc t)
    let Θ := bondiRadial A r (bondiRadial A r φ)
    w < t → t < vc t → 0 < r p₀ → partialU A r p₀ ≠ 0 →
    0 < bondiRadial A r φ p₀ → 0 < Θ p₀ →
    ∃ a₀ < t, ∃ v₀ < vc t, ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let D := Icc a₀ t ×ˢ Icc v₀ (vc t)
      let Θe := bondiRadial D re (bondiRadial D re φe)
      IsDoubleNullSolution 3 Λ D Ωe re φe ∧
      re p₀ = r p₀ ∧ partialU D re p₀ = partialU A r p₀ ∧
      partialV D re p₀ = k * partialV A r p₀ ∧
      Model2.renormLapse D Ωe re p₀ = Model2.renormLapse A Ω r p₀ ∧
      partialU D φe p₀ = (1 - ε) * partialU A φ p₀ ∧
      partialV D φe p₀ = (1 - ε) * k * partialV A φ p₀ ∧ Θe p₀ = (1 - ε) * Θ p₀ ∧
      ∀ᶠ a in 𝓝[<] t,
        let DB := b0D a
        let p := (a, vc a)
        let Θb := bondiRadial DB r (bondiRadial DB r φ)
        let Ψ := fun q => Θe q - (1 - ε) * Θb q
        let Pe := bondiSecondCoefficient Λ D Ωe re
        let Pb := bondiSecondCoefficient Λ DB Ω r
        let F := fun q => bondiSecondSource Λ D Ωe re φe q -
          (1 - ε) * bondiSecondSource Λ DB Ω r φ q
        w < a ∧ RrChainC.firstStrip c Λ a ε ⊆ D ∧ p ∈ DB ∧ p ∈ interior D ∧
        p ∈ closure (D \ closure DB) ∧ 0 < Θb p ∧ partialU D Ψ p = 0 ∧
        -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θb p < 0 := by
  intro t vc A p₀ Θ hwt htv hr hru hφr hΘ
  have ht : t < 0 := uEps_neg hε.1
  have hvct : vc t < 0 := by
    rw [show vc t = vCurve (cEps c ε) Λ t from rfl, Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hp₀ : p₀ ∈ A := ⟨hwt.le, htv.le, hvct⟩
  have hrv := hv p₀ hp₀
  have hγ : 0 < Model2.renormLapse A Ω r p₀ :=
    div_pos (hSol.2.2.2.2.2.1 p₀ hp₀) hrv
  let s := 1 - ε
  have hs : 0 < s := sub_pos.mpr hε.2
  have hs₁ : s < 1 := sub_lt_self _ hε.1
  obtain ⟨a₀, ha₀, v₀, hv₀, Ωe, re, φe, hSole, hre, hrue, hrve, hγe, hφue, hφve, hΘe⟩ :=
    exists_rectangle_with_corner_jets (Λ := Λ) (u := t) (v := vc t) hr hru
      (mul_pos hk hrv) hγ (φu := s * partialU A φ p₀)
      (φv := s * k * partialV A φ p₀) (Θ := s * Θ p₀)
  let D := Icc a₀ t ×ˢ Icc v₀ (vc t)
  refine ⟨a₀, ha₀, v₀, hv₀, Ωe, re, φe, hSole, hre, hrue, hrve, hγe, hφue, hφve, hΘe, ?_⟩
  let Θe := bondiRadial D re (bondiRadial D re φe)
  let Pe := bondiSecondCoefficient Λ D Ωe re
  let Pa := bondiSecondCoefficient Λ A Ω r
  let F := fun q => bondiSecondSource Λ D Ωe re φe q - s * bondiSecondSource Λ A Ω r φ q
  let rhs := fun q => -Pe q * (Θe q - s * Θ q) + F q - s * (Pe q - Pa q) * Θ q
  change partialV D re p₀ = k * partialV A r p₀ at hrve
  change partialV D φe p₀ = s * k * partialV A φ p₀ at hφve
  have hφre : bondiRadial D re φe p₀ = s * bondiRadial A r φ p₀ := by
    rw [bondiRadial, bondiRadial, hrve, hφve]
    field_simp [hk.ne', hrv.ne']
  have hsign : rhs p₀ < 0 := by
    have heq := matchedCorner_rhs (Λ := Λ) hre hrue hγe hφue hφre hΘe
    change rhs p₀ = _ at heq
    rw [heq]
    have hs₂ : 0 < 1 - s ^ 2 := by nlinarith [mul_pos hs (sub_pos.mpr hs₁)]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hγ) (sq_pos_of_pos hr))
      hs) hs₂) (pow_pos hφr _)
  have hp₀e : p₀ ∈ D := ⟨⟨ha₀.le, le_rfl⟩, ⟨hv₀.le, le_rfl⟩⟩
  obtain ⟨hΘa, hPa, hFa⟩ := transportValues_continuousWithinAt hSol hp₀ hr hrv
  have hre₀ : 0 < re p₀ := hre.symm ▸ hr
  have hrve₀ : 0 < partialV D re p₀ := hrve.symm ▸ mul_pos hk hrv
  obtain ⟨hΘeC, hPe, hFe⟩ := transportValues_continuousWithinAt hSole hp₀e hre₀ hrve₀
  have hΘa' := hΘa.mono (show A ∩ D ⊆ A from inter_subset_left)
  have hPe' := hPe.mono (show A ∩ D ⊆ D from inter_subset_right)
  have hc : ContinuousWithinAt rhs (A ∩ D) p₀ :=
    ((hPe'.neg.mul ((hΘeC.mono inter_subset_right).sub (hΘa'.const_mul _))).add
      ((hFe.mono inter_subset_right).sub ((hFa.mono inter_subset_left).const_mul _))).sub
      (((hPe'.sub (hPa.mono inter_subset_left)).const_mul _).mul hΘa')
  have hcont : Continuous vc := by
    have hformula : vc = fun x => -(Riid288.curveK (cEps c ε) Λ * |x| ^ ((cEps c ε) ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hd)
    rw [hformula]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  let point := fun a => (a, vc a)
  have hpoint : Continuous point := continuous_id.prodMk hcont
  have hto : Tendsto point (𝓝[<] t) (𝓝 p₀) :=
    hpoint.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hAnear : ∀ᶠ a in 𝓝[<] t, w < a ∧ a < vc a ∧ vc a < 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hwt),
      continuous_id.continuousAt.eventually_lt hcont.continuousAt htv |>.filter_mono nhdsWithin_le_nhds,
      hto.eventually ((isOpen_lt continuous_snd continuous_const).mem_nhds hvct)] with a ha hv hneg
    exact ⟨ha, hv, hneg⟩
  have hgeom := firstStrip_eventually_in_corner_rectangle hΛ hε.1 hd ha₀ hv₀
  have htoAD : Tendsto point (𝓝[<] t) (𝓝[A ∩ D] p₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hto, ?_⟩
    filter_upwards [hAnear, hgeom] with a ha hg
    exact ⟨⟨ha.1.le, ha.2.1.le, ha.2.2⟩, interior_subset hg.2⟩
  have hsign' := htoAD.eventually (hc.eventually_lt continuousWithinAt_const hsign)
  have hTheta' := htoAD.eventually (continuousWithinAt_const.eventually_lt hΘa' hΘ)
  have hRE := (hSole.2.2.2.1.continuousOn p₀ hp₀e).mono (show A ∩ D ⊆ D from inter_subset_right)
  have hVE := ((DoubleNull.contDiffOn_partialV (n := 1) (hSole.2.2.2.1.of_le (by decide))
    hSole.2.1).continuousOn p₀ hp₀e).mono (show A ∩ D ⊆ D from inter_subset_right)
  have hr' := htoAD.eventually (continuousWithinAt_const.eventually_lt hRE hre₀)
  have hv' := htoAD.eventually (continuousWithinAt_const.eventually_lt hVE hrve₀)
  filter_upwards [hAnear, hgeom, hsign', hTheta', hr', hv'] with a ha hg hsigna hΘa hreₐ hrveₐ
  have hp : point a ∈ b0D a := ⟨le_rfl, ha.2.1.le, ha.2.2⟩
  have hsub : b0D a ⊆ A := fun q hq => ⟨ha.1.le.trans hq.1, hq.2⟩
  obtain ⟨hΘeq, hPeq, hFeq⟩ := transportValues_restrict hSol
    (uniqueDiffOn_b0D (ha.2.1.trans ha.2.2)) hsub (fun q hq => (hv q hq).ne') hp
  have hpe : point a ∈ D ∩ closure (interior D) := ⟨interior_subset hg.2, subset_closure hg.2⟩
  have hdiffe := (secondTransportAt hSole hpe hreₐ hrveₐ).1
  have hΘpos := hΘeq.symm ▸ hΘa
  have hedge := initialEdge_interior_mem_closure_exterior hg.2
  have hzero := differenceDerivative_zero_at_exterior_edge (ε := ε) hs.ne'
    hedge hdiffe hΘpos.ne'
  refine ⟨ha.1, hg.1, hp, hg.2, hedge, hΘpos, hzero, ?_⟩
  change -Pe (point a) * (Θe (point a) - s * bondiRadial (b0D a) r
      (bondiRadial (b0D a) r φ) (point a)) +
    (bondiSecondSource Λ D Ωe re φe (point a) -
      s * bondiSecondSource Λ (b0D a) Ω r φ (point a)) -
    s * (Pe (point a) - bondiSecondCoefficient Λ (b0D a) Ω r (point a)) *
      bondiRadial (b0D a) r (bondiRadial (b0D a) r φ) (point a) < 0
  rw [hΘeq, hPeq, hFeq]
  exact hsigna

end CriticalCollapse.Cond.O2D2
