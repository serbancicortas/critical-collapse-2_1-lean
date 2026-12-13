module

public import CriticalCollapse.Proofs.FrontierW81.Cone
public import CriticalCollapse.Proofs.FrontierW84.Reduction
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Bpx292.GaugeCovariance
public import CriticalCollapse.Proofs.Bpx292.GaugeCones
public import CriticalCollapse.Proofs.B0ChainC.Main

@[expose] public section
namespace CriticalCollapse.FrontierW86

open Set Filter Topology B0 B0x287 B0ChainB Bpx292 DoubleNull Elem FrontierBP
open scoped ContDiff

/-- Graph node BP-GAUGE.
The incoming-radius gauge is fixed by the zero branch and transports
every nonnegative branch by the same increasing null change of coordinates. -/
theorem bpGauge {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V₀ : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V₀) :
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let φ₀ := initialScalar n uIn V₀ rb φb
    let Ω₀ := gaugeLapse n uIn V₀ Ωb rb
    let r₀ := gaugeRadius n uIn V₀ rb
    let f := incomingGauge r₀ vStar
    let fi := incomingInverse r₀ vStar
    let I := Ico 0 vStar
    let Ibar := Ico (-vStar) 0
    let Jbar := Icc 0 (2*R-vStar)
    let Φ := barMap r₀ vStar
    let a₀ := barO r₀ vStar Ω₀ (-vStar,0)
    let γ₀ := barG r₀ vStar D₀ Ω₀ r₀
    ContDiffOn ℝ 4 f I ∧
    (∀ u ∈ I, derivWithin f I u = -2 * partialU D₀ r₀ (u,vStar) ∧
      0 < derivWithin f I u) ∧
    f 0 = -vStar ∧ Tendsto f (𝓝[<] vStar) (𝓝 0) ∧
    IsIncrDiffeoOn 4 f fi I Ibar ∧
    (∀ lam : ℝ, 0 ≤ lam → ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω r φ →
      let Db := barD r₀ vStar D
      let Ωbar := barO r₀ vStar Ω
      let rbar := barPull r₀ vStar r
      let φbar := barPull r₀ vStar φ
      EqOn f (incomingGauge r vStar) I ∧
      (∀ u ∈ I, derivWithin f I u = -2 * partialU D r (u,vStar)) ∧
      (∀ p ∈ D, vStar ≤ p.2 →
        Ωbar (Φ p) = Ω p / derivWithin f I p.1 ∧ rbar (Φ p) = r p ∧ φbar (Φ p) = φ p) ∧
      IsDoubleNullSolution 3 Λ Db Ωbar rbar φbar ∧
      (∀ p ∈ D, vStar ≤ p.2 →
        hawkingMass Λ Db Ωbar rbar (Φ p) = hawkingMass Λ D Ω r p ∧
        SignType.sign (partialV Db rbar (Φ p)) = SignType.sign (partialV D r p) ∧
        barTheta r₀ vStar D r φ (Φ p) = Model2.renormDvPhi D r φ p ∧
        barG r₀ vStar D Ω r (Φ p) * derivWithin f I p.1 = Model2.renormLapse D Ω r p) ∧
      Db ∩ {q | q.2 = 0} = Ibar ×ˢ ({0} : Set ℝ) ∧
      (∀ u ∈ Ibar, 2 * rbar (u,0) = -u) ∧
      Db ∩ {q | q.1 = -vStar} = ({-vStar} : Set ℝ) ×ˢ Jbar ∧
      (∀ v ∈ Jbar, 2 * rbar (-vStar,v) = v + vStar)) ∧
    0 < a₀ ∧ γ₀ (-vStar,0) = 2*a₀ ∧
    ∃ Γplus : ℝ, IsGreatest ((fun v => γ₀ (-vStar,v)/γ₀ (-vStar,0)) '' Jbar) Γplus := by
  intro R vStar D₀ φ₀ Ω₀ r₀ f fi I Ibar Jbar Φ a₀ γ₀
  have hsol := hBg.1
  have hext := hBg.2.2.1
  have hgauge := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hv : vStar ∈ Ioo 0 (2*R) := ⟨hgauge.2.2.1.1,hgauge.2.2.1.2.1⟩
  have hD₀ : D₀ = {p ∈ domainOfDependence R | p.1 < vStar} := rfl
  have hm₀ := (B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext).2.1
  have hcone := FrontierW81.bpCone hn hΛ huIn hBg hVflat
  have hred := FrontierW84.bpRed hn hΛ huIn hsol hext hVflat
  obtain ⟨hC4,hder,hzero,_⟩ := bpGauge_regularity hΛ hv.1 hv.2 hm₀.1 hD₀
  obtain ⟨hf,_⟩ := bpGauge_diffeomorphism hΛ hv.1 hv.2 hm₀.1 hD₀
  have hlim : Tendsto f (𝓝[<] vStar) (𝓝 0) := by
    change Tendsto (fun u => -2 * r₀ (u,vStar)) (𝓝[<] vStar) (𝓝 0)
    simpa only [mul_zero] using hcone.1.2.const_mul (-2)
  have hf' : ∀ u ∈ I, derivWithin f I u = -2 * partialU D₀ r₀ (u,vStar) ∧
      0 < derivWithin f I u := by
    intro u hu
    refine ⟨(hder u hu).2.1,?_⟩
    rw [(hder u hu).2.1]
    linarith only [(hcone.2.1 u hu).1]
  have hJzero : (0 : ℝ) ∈ Jbar := ⟨le_rfl,by linarith [hv.2]⟩
  have hBranch : ∀ (lam : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω r φ →
      (∀ p ∈ D, p.1 < vStar) ∧
      (∀ u ∈ I, (u,vStar) ∈ D ∧ r (u,vStar) = r₀ (u,vStar)) := by
    intro lam D Ω r φ hm
    have red := hred lam D Ω r φ hm
    exact ⟨red.2.2.1,fun u hu => ⟨(red.2.2.2 u hu).1,(red.2.2.2 u hu).2.2.1⟩⟩
  refine ⟨hC4,hf',hzero,hlim,hf,?_,?_⟩
  · intro lam _ D Ω r φ hm Db Ωbar rbar φbar
    obtain ⟨hDu,hline⟩ := hBranch lam D Ω r φ hm
    obtain ⟨hbar,hcov⟩ := bpGauge_covariance_of_domain hΛ hv hD₀ hm₀ lam hm hDu
    obtain ⟨hin,hout,_⟩ := bpGauge_coneNormalizations_of_reduction hΛ hv hD₀ hm₀ lam hm
      (hred lam D Ω r φ hm).2.2.2
    have hEq : EqOn f (incomingGauge r vStar) I := by
      intro u hu
      simp only [f,incomingGauge,(hline u hu).2]
    have hcoords : ∀ p ∈ D, vStar ≤ p.2 → p.1 ∈ I ∧ p.2 - vStar ∈ Jbar := by
      intro p hp hvp
      have hT := hm.1.2.1 hp
      exact ⟨⟨hT.1,hDu p hp⟩,⟨sub_nonneg.mpr hvp,sub_le_sub_right hT.2.2 _⟩⟩
    refine ⟨hEq,?_,?_,hbar,?_,?_,fun u hu => (hin u hu).2,?_,fun v hv => (hout v hv).2⟩
    · intro u hu
      have hrC := hm.1.2.2.2.2.2.1.2.2.2.1
      have hd := (BpTsc.traceU_derivative
        (hrC.differentiableOn (by norm_num) _ (hline u hu).1)
        (fun t ht => (hline t ht).1)).const_mul (-2)
      have hd' : HasDerivWithinAt (incomingGauge r vStar) (-2 * partialU D r (u,vStar)) I u := hd
      exact (hd'.congr_of_mem hEq hu).derivWithin (hf.uniqueDiffOn u hu)
    · intro p hp hvp
      have hi := hf.leftInvOn (hcoords p hp hvp).1
      change Ω (fi (f p.1), p.2-vStar+vStar) / derivWithin f I (fi (f p.1)) =
        Ω p / derivWithin f I p.1 ∧
        r (fi (f p.1), p.2-vStar+vStar) = r p ∧
        φ (fi (f p.1), p.2-vStar+vStar) = φ p
      rw [show fi (f p.1) = p.1 from hi,sub_add_cancel]
      exact ⟨rfl,rfl,rfl⟩
    · intro p hp hvp
      obtain ⟨ha,hb,_,_,hc,hd⟩ := hcov p hp hvp
      exact ⟨ha,hb,hc,hd⟩
    · ext q
      constructor
      · rintro ⟨⟨p,hp,rfl⟩,hz⟩
        exact ⟨hf.mapsTo (hcoords p hp.1 hp.2).1,hz⟩
      · rintro ⟨hu,hz⟩
        obtain ⟨u,v⟩ := q
        change v = 0 at hz
        subst v
        exact ⟨(hin u hu).1,rfl⟩
    · ext q
      constructor
      · rintro ⟨⟨p,hp,rfl⟩,hz⟩
        exact ⟨hz,(hcoords p hp.1 hp.2).2⟩
      · rintro ⟨hz,hv⟩
        obtain ⟨u,v⟩ := q
        change u = -vStar at hz
        subst u
        exact ⟨(hout v hv).1,rfl⟩
  · have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
    have hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω₀ r₀
        (gaugeScalar n uIn V₀ rb φb) := hdatum.symm ▸ hm₀
    let Db := barD r₀ vStar D₀
    let Ωbar := barO r₀ vStar Ω₀
    let rbar := barPull r₀ vStar r₀
    have hbar := (bpGauge_covariance_of_domain hΛ hv hD₀ hm₀ 0 hm
        (hBranch 0 D₀ Ω₀ r₀ _ hm).1).1
    obtain ⟨_,hout,ha⟩ := bpGauge_coneNormalizations_of_reduction hΛ hv hD₀ hm₀ 0 hm
      (hred 0 D₀ Ω₀ r₀ _ hm).2.2.2
    have htrace (v : ℝ) (hv' : v ∈ Jbar) : rbar (-vStar,v) = (v+vStar)/2 := by
      linarith only [(hout v hv').2]
    have hgamma (v : ℝ) (hv' : v ∈ Jbar) : γ₀ (-vStar,v) = 2 * Ωbar (-vStar,v) := by
      have hd : HasDerivWithinAt (fun t => rbar (-vStar,t))
          (partialV Db rbar (-vStar,v)) Jbar v := BpTsc.traceV_derivative
        (hbar.2.2.2.1.differentiableOn (by norm_num) _ (hout v hv').1)
        (fun t ht => (hout t ht).1)
      have he := ((hasDerivAt_id v).add_const vStar).div_const 2
      have hV : partialV Db rbar (-vStar,v) = 1/2 := by
        have hU := uniqueDiffOn_Icc (by linarith [hv.2] : 0 < 2*R-vStar) v hv'
        have he' : HasDerivWithinAt (fun t => rbar (-vStar,t)) (1/2) Jbar v :=
          he.hasDerivWithinAt.congr_of_mem htrace hv'
        exact (hd.derivWithin hU).symm.trans (he'.derivWithin hU)
      change Ωbar (-vStar,v) / partialV Db rbar (-vStar,v) = _
      rw [hV]
      ring
    refine ⟨ha,hgamma 0 hJzero,?_⟩
    have hCont : ContinuousOn (fun v => γ₀ (-vStar,v) / γ₀ (-vStar,0)) Jbar := by
      apply ContinuousOn.congr (f := fun v => (2 * Ωbar (-vStar,v)) / γ₀ (-vStar,0))
      · exact (continuousOn_const.mul (hbar.2.2.1.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) (fun t ht => (hout t ht).1))).div_const _
      · intro t ht
        exact congrArg (fun z => z / γ₀ (-vStar,0)) (hgamma t ht)
    exact (isCompact_Icc.image_of_continuousOn hCont).exists_isGreatest
      ⟨_,⟨0,hJzero,rfl⟩⟩

end CriticalCollapse.FrontierW86
