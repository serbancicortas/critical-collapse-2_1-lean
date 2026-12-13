module

public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
import CriticalCollapse.Proofs.Prio4.FirstStripAmbientBackgroundCurve
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem RiEps NCData MiscBGB RrChainA DoubleNull LocRi191 Ri211

set_option autoImplicit false

/-- Read the derivatives of a Region I difference in the two ambient domains,
including on the matching curve. -/
private theorem firstStrip_restrictScaledDifference {I D E : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {s : ℝ} (hI : UniqueDiffOn ℝ I) (hiD : I ⊆ D) (hiE : I ⊆ E)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    {p : ℝ × ℝ} (hp : p ∈ I) :
    partialU I (fun q => f q - s*g q) p = partialU D f p - s*partialU E g p ∧
    partialV I (fun q => f q - s*g q) p = partialV D f p - s*partialV E g p := by
  have hf' := hf p (hiD hp)
  have hg' := hg p (hiE hp)
  have hsg : DifferentiableWithinAt ℝ (fun q => s*g q) I p :=
    (hg'.mono hiE).const_mul s
  constructor
  · rw [partialU_sub (hI p hp) (hf'.mono hiD) hsg,
      GT03.partialU_const_mul s (hI p hp) (hg'.mono hiE),
      Model2.partialU_subset hiD hI hp hf', Model2.partialU_subset hiE hI hp hg']
  · rw [partialV_sub (hI p hp) (hf'.mono hiD) hsg,
      GT03.partialV_const_mul s (hI p hp) (hg'.mono hiE),
      Model2.partialV_subset hiD hI hp hf', Model2.partialV_subset hiE hI hp hg']

/-- Proposition 6.4, matching data in L.2582, L.2609–2610 and L.2625–2629.
RR-63-D supplies the first radius and scalar differences and the scalar
value anchor on the prescribed solution, with derivatives on its ambient
domain. The cutoffs and coefficient are uniform in the incoming cone. -/
theorem firstStrip_prescribedMatchingAndEnergyData {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let δ := 1 + alphaC c / (2*c^2) - alphaC c
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let I := regionIEps uIn t c Λ ε
      ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      I ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
      HasCenterData D (phiCenterLog (cEps c ε)) Ωe re φe →
      (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      ((∀ p ∈ I, |radiusDifference r re p| ≤ C*ε*(r p)^2*|p.1| ∧
        |partialU I (radiusDifference r re) p| ≤ C*ε*r p*|p.1|) ∧
       (∀ u ∈ Icc uIn t,
        let p := (u,vCurveEps c Λ ε u)
        let f := scalarDifference φ φe ε
        |partialU I f p| ≤ C*ε*|u|^(δ-4*θ) ∧
        |partialV I f p| ≤ C*ε*(|u|^(c^2+1)*|p.2|^(-c^2)*|u/p.2|^θ + |u|^(δ-4*θ)))) ∧
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurveEps c Λ ε u)
        |re p - r p| ≤ C*ε*(r p)^2*|u| ∧
        |partialU D re p - partialU (b0D uIn) r p| ≤ C*ε*r p*|u| ∧
        |partialV D re p - partialV (b0D uIn) r p| ≤ C*ε*(r p)^2*|u/p.2|^(c^2+θ) ∧
        |φe p - (1-ε)*φ p| ≤ C*ε*r p*|u|^(δ-2*θ) ∧
        |partialU D φe p - (1-ε)*partialU (b0D uIn) φ p| ≤ C*ε*|u|^(δ-4*θ) ∧
        |partialV D φe p - (1-ε)*partialV (b0D uIn) φ p| ≤
          C*ε*(|u|^(c^2+1)*|p.2|^(-c^2)*|u/p.2|^θ + |u|^(δ-4*θ)) := by
  intro c θ δ
  obtain ⟨UD,hUD,eD,heD,C,hC,HD⟩ := FrontierRR.rr63D_constructedSourceContract hn hΛ hη
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UD (min UG (bgSourceCutoff hn hΛ))
  let eΛ := 1/(16*(1+|Real.log |Λ| / Real.log 4|))
  let e := min eD (min (1/16) eΛ)
  have huG : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have he16 : e ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨U,lt_min hUD (lt_min hUG.1 (bgSourceCutoff_pos hn hΛ)),
    e,lt_min heD (lt_min (by norm_num) (by dsimp [eΛ]; positivity)),C,hC,?_⟩
  intro uIn hu Ω r φ hBg hBC ε he t I D Ωe re φe hiD hs hCe hT
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {a : ℝ} (h : e ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hut,hWidth,_⟩ := HG c hc uIn (cone huG) ε (cut he16)
  obtain ⟨Z,hZ,hZE,_,hZR,hZφ,_,hCZ,_,_,_,hRows⟩ :=
    HD c hc uIn (cone (min_le_left _ _)) ε (cut (min_le_left _ _))
  change Z.domainEps = I at hZE
  obtain ⟨ha,hb⟩ := rrP_sourceParameterBounds hn hc
  have hiZ : I ⊆ Z.domain := by
    rw [hZ]
    apply rrP_enlargedRegionInclusion hΛ ha hb he.1
      ((cut he16).2.trans_le (min_le_left _ _)).le
    · exact (neg_le_neg (huG.trans (hUG.2.trans (by norm_num)))).trans hu.1
    · exact (he.2.trans_le (min_le_left _ _)).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))
  have hiB : I ⊆ b0D uIn := by
    intro p hp
    have hz := hZ ▸ hiZ hp
    exact ⟨hp.1,hp.2.2.1,hz.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))⟩
  have hBG := BnChainA.bnasm_regionI_background_agreement hn hΛ
    (cone ((min_le_right _ _).trans (min_le_right _ _))) hBg hBC
  have hrZ : EqOn Z.radius r I :=
    fun p hp => (hZR (hiZ hp)).trans (hBG p (hiB hp)).2.1.symm
  have hφZ : EqOn Z.phi φ I := by
    intro p hp
    rw [hZφ (hiZ hp)]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul] using
      (hBG p (hiB hp)).2.2.symm
  have hZSol := hZE ▸ Z.solutionEps
  have hIC := hasCenterData_restrict (gtContU_solution_two hs) hCe hiD hZSol.2.1
  have hCone v (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      re (t,v) = Z.radiusEps (t,v) ∧ φe (t,v) = Z.phiEps (t,v) := by
    have hp : (t,v) ∈ I := ⟨hut.le,le_rfl,hv⟩
    rw [Z.radius_data v hv,Z.scalar_data v hv,hrZ hp,hφZ hp]
    exact hT v hp
  have hZCentre : HasCenterData I (phiCenterLog (cEps c ε)) Z.OmegaEpsSq Z.radiusEps Z.phiEps := hZE ▸ hCZ
  have hZpos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) : 0 < partialV I Z.radiusEps (t,v) := by
    rw [← hZE,Z.dRadius_eq hv]
    exact Z.dRadius_pos v hv
  have hEq := r63b4_prescribedRegionI_eq hΛ (uEps_neg he.1) hut.le Z.hab
    (Model2.isDoubleNullSolution_mono hs hiD hZSol.2.1) hZSol hIC hZCentre
    (fun v hv => (hCone v hv).1) (fun v hv => (hCone v hv).2)
    hZpos
  have hr : EqOn (radiusDifference Z.radius Z.radiusEps) (fun q => re q-r q) I :=
    fun q hq => by simp only [radiusDifference,hrZ hq,(hEq q hq).2.1]
  have hφ : EqOn (scalarDifference Z.phi Z.phiEps ε) (fun q => φe q-(1-ε)*φ q) I :=
    fun q hq => by simp only [scalarDifference,hφZ hq,(hEq q hq).2.2]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨_,_,_,hu,hz,_⟩ := hRows p (hZE.symm ▸ hp)
    rw [hZE,partialU_congr hr hp,hrZ hp] at hu
    rw [hr hp,hrZ hp] at hz
    exact ⟨hz,hu⟩
  · intro u hu' p f
    have hp : p ∈ I := ⟨hu'.1,hu'.2,(hWidth u hu').le,le_rfl⟩
    obtain ⟨_,_,_,_,_,_,hu,hv,_⟩ := hRows p (hZE.symm ▸ hp)
    rw [hZE,partialU_congr hφ hp] at hu
    rw [hZE,partialV_congr hφ hp] at hv
    exact ⟨hu,hv⟩
  intro u hu' p
  have hp : p ∈ I := ⟨hu'.1,hu'.2,(hWidth u hu').le,le_rfl⟩
  obtain ⟨_,_,hrV,hrU,hr₀,hφ₀,hφU,hφV,_⟩ := hRows p (hZE.symm ▸ hp)
  rw [hZE] at hrV hrU hφU hφV
  have hr' := firstStrip_restrictScaledDifference (s := 1) hZSol.2.1 hiD hiB
    (hs.2.2.2.1.differentiableOn (by norm_num)) (hBg.2.2.2.1.differentiableOn (by norm_num)) hp
  simp only [one_mul] at hr'
  have hφ' := firstStrip_restrictScaledDifference (s := 1-ε) hZSol.2.1 hiD hiB
    (hs.2.2.2.2.1.differentiableOn (by norm_num)) (hBg.2.2.2.2.1.differentiableOn (by norm_num)) hp
  rw [hr hp,hrZ hp] at hr₀
  rw [hφ hp,hrZ hp] at hφ₀
  rw [partialU_congr hr hp,hr'.1,hrZ hp] at hrU
  rw [partialV_congr hr hp,hr'.2,hrZ hp] at hrV
  rw [partialU_congr hφ hp,hφ'.1] at hφU
  rw [partialV_congr hφ hp,hφ'.2] at hφV
  exact ⟨hr₀,hrU,hrV,hφ₀,hφU,hφV⟩

/-- The ambient matching rows and scalar value anchor on the prescribed solution. -/
theorem firstStrip_prescribedMatchingDifferences {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let δ := 1 + alphaC c / (2*c^2) - alphaC c
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let I := regionIEps uIn t c Λ ε
      ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      I ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
      HasCenterData D (phiCenterLog (cEps c ε)) Ωe re φe →
      (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurveEps c Λ ε u)
        |re p - r p| ≤ C*ε*(r p)^2*|u| ∧
        |partialU D re p - partialU (b0D uIn) r p| ≤ C*ε*r p*|u| ∧
        |partialV D re p - partialV (b0D uIn) r p| ≤ C*ε*(r p)^2*|u/p.2|^(c^2+θ) ∧
        |φe p - (1-ε)*φ p| ≤ C*ε*r p*|u|^(δ-2*θ) ∧
        |partialU D φe p - (1-ε)*partialU (b0D uIn) φ p| ≤ C*ε*|u|^(δ-4*θ) ∧
        |partialV D φe p - (1-ε)*partialV (b0D uIn) φ p| ≤
          C*ε*(|u|^(c^2+1)*|p.2|^(-c^2)*|u/p.2|^θ + |u|^(δ-4*θ)) := by
  intro c θ δ
  obtain ⟨U,hU,e,he,C,hC,H⟩ := firstStrip_prescribedMatchingAndEnergyData hn hΛ hη
  refine ⟨U,hU,e,he,C,hC,?_⟩
  intro a ha Ω r φ hs hc ε hε t I D Ωe re φe hID hse hce htr
  exact (H a ha Ω r φ hs hc ε hε D Ωe re φe hID hse hce htr).2

/-- The relative scalar slope in BG-CEPS has the background weight required
by the C¹ interface on the matching curve. -/
private theorem firstStrip_matchingScalarWeight {x y c B z err : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (herr : |err| ≤ B)
    (hz : z = c / (Real.sqrt (x*y)+y) * (1+err)) :
    |z| ≤ (c*(1+B))*x^(-(1/2 : ℝ))*y^(-(1/2 : ℝ)) := by
  have hroot : 0 < Real.sqrt (x*y) := Real.sqrt_pos.2 (mul_pos hx hy)
  have hfac : |1+err| ≤ 1+B := (abs_add_le 1 err).trans (by simpa using add_le_add_left herr 1)
  rw [hz,abs_mul,abs_of_pos (div_pos hc (add_pos hroot hy))]
  calc
    _ ≤ (c/Real.sqrt (x*y))*(1+B) := mul_le_mul
      (div_le_div_of_nonneg_left hc.le hroot (le_add_of_nonneg_right hy.le)) hfac
      (abs_nonneg _) (div_nonneg hc.le hroot.le)
    _ = _ := by
      rw [Real.sqrt_mul hx.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
        Real.rpow_neg hx.le,Real.rpow_neg hy.le,div_eq_mul_inv,mul_inv_rev]
      ring

/-- Proposition 6.4, L.2582 and L.2609–2610. The entire five-row matching
premise of the C¹ skeleton and the incoming scalar anchor hold on every
prescribed development of the standing background with common cutoffs. -/
theorem firstStrip_c1MatchingAndAnchor {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    let θ := η/(40*(n:ℝ))
    let α := alphaC c
    ∃ B > 0, ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps uIn t c Λ ε
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let DB := b0D uIn
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe →
        (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
        (∀ u ∈ Icc uIn t,
          let p := (u, vCurve d Λ u)
          let δ₁ := 1 - α + (c^2 + 1) / 2
          |re p - r p| ≤ B * ε * (r p)^2 * |u| ∧
          |partialU De re p - partialU DB r p| ≤ B * ε * r p * |u| ∧
          |partialV DB φ p| ≤ B * |u|^(-(1 / 2 : ℝ)) * |p.2|^(-(1 / 2 : ℝ)) ∧
          |partialU De φe p - (1 - ε) * partialU DB φ p| ≤ B * ε * |u|^(δ₁ - 4 * θ) ∧
          |partialV De φe p - (1 - ε) * partialV DB φ p| ≤ B * ε *
            (|u|^(c^2 + 1) * |p.2|^(-(c^2)) * |u / p.2|^θ + |u|^(δ₁ - 4 * θ))) ∧
        (let vc := vCurveEps c Λ ε uIn
         |φe (uIn,vc) - (1-ε)*φ (uIn,vc)| ≤
           B*ε*r (uIn,vc)*|uIn|^(1+α/(2*c^2)-α-2*θ)) := by
  intro c θ α
  obtain ⟨UD,hUD,eD,heD,C,hC,HD⟩ := firstStrip_prescribedMatchingDifferences hn hΛ hη
  obtain ⟨eB,heB,_,_,UB,hUB,A,hA,HB⟩ := Prio4.bgCeps_onAmbientBackground hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UD (min UB UG)
  let E := min eD (min eB (1/16))
  let B := max C (c*(1+A))
  have hC' : C ≤ B := le_max_left _ _
  refine ⟨B,hC.trans_le hC',U,lt_min hUD (lt_min hUB hUG.1),
    E,lt_min heD (lt_min heB (by norm_num)),?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hBC ε he t d I r φ DB De Ωe re φe hiE hs hCe hTrace
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {a : ℝ} (h : E ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have uCuts : U ≤ UD ∧ U ≤ UB ∧ U ≤ UG := by simp [U,min_le_iff]
  have eCuts : E ≤ eD ∧ E ≤ eB ∧ E ≤ 1/16 := by simp [E,min_le_iff]
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hBg).1
  have hR := HD uIn (cone uCuts.1) _ r φ hPaper hBC ε (cut eCuts.1)
    De Ωe re φe hiE hs hCe hTrace
  obtain ⟨hut,_,_⟩ := HG c (b0c_sq_eq n hn) uIn (cone uCuts.2.2) ε (cut eCuts.2.2)
  have hBackground := HB uIn (cone uCuts.2.1) V₀ hV₀ Ωb rb φb hBg hBC ε
    ⟨he.1,(he.2.le.trans (min_le_left _ _)).trans eCuts.2.1⟩
  have expand {v w : ℝ} (h : |v| ≤ C*w) : |v| ≤ B*w :=
    h.trans (mul_le_mul_of_nonneg_right hC' (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hC))
  constructor
  · intro u hu' p δ₁
    obtain ⟨hr,hrU,_,_,hφU,hφV⟩ := hR u hu'
    obtain ⟨hp,_,_,_,_,_,_,_,_,_,err,hval,herr⟩ := hBackground u hu'
    have hvc : vCurveEps c Λ ε u = vCurve d Λ u := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
    rw [hvc] at hr hrU hφU hφV hp hval
    have hx : |u| ≤ 1 := by
      rw [abs_of_neg (hu'.2.trans_lt (uEps_neg he.1))]
      have hu1 : -(1:ℝ) ≤ u := (((neg_le_neg (uCuts.2.2.trans (hUG.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)))).trans hu.1).trans hu'.1)
      linarith only [hu1]
    have hβ : 0 ≤ 2 - c^2*(c^2+1) := (b0Par_two_sub_alpha n hn).2.1.le
    have herr' := herr.trans (mul_le_of_le_one_right hA.le
      (Real.rpow_le_one (abs_nonneg _) hx hβ))
    have hw := firstStrip_matchingScalarWeight (abs_pos.mpr (hu'.2.trans_lt (uEps_neg he.1)).ne)
      (abs_pos.mpr hp.2.2.ne) (b0Par_c_pos n hn) herr' hval
    have hd : 1 + alphaC c/(2*c^2) - alphaC c = δ₁ := by
      have hc2 : c^2 ≠ 0 := (sq_pos_of_pos (b0Par_c_pos n hn)).ne'
      dsimp only [δ₁,α,alphaC]
      field_simp [hc2, (show c ≠ 0 from (b0Par_c_pos n hn).ne')]
      ring
    rw [hd] at hφU hφV
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [mul_assoc] using expand (by simpa only [mul_assoc] using hr)
    · simpa only [mul_assoc] using expand (by simpa only [mul_assoc] using hrU)
    · exact hw.trans (by gcongr; exact le_max_right _ _)
    · simpa only [mul_assoc] using expand (by simpa only [mul_assoc] using hφU)
    · simpa only [mul_assoc] using expand (by simpa only [mul_assoc] using hφV)
  · have h := (hR uIn ⟨le_rfl,hut.le⟩).2.2.2.1
    simpa only [mul_assoc] using expand (by simpa only [mul_assoc] using h)

end CriticalCollapse.Cond
