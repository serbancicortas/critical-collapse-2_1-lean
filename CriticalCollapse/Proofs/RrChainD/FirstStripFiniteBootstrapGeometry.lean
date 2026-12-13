module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredGeometry
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteScalarImprovement
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredPast
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredPowerRadius
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredBootstrap
public import CriticalCollapse.Proofs.EpsChainB.FirstStripDevelopmentScalarBulk

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory NCData Elem EpsChainB RrChainC Geom Riixi300

/-- RR64B-CLOSE §3, GT-CONT §2.9. The finite matching curve gives the improved sublevels and the
relative radius and lapse estimates on the same physical test past. -/
theorem rr64b1_finiteCoveredBootstrapGeometry
    (n : ℕ) (c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*(n:ℝ)))
    (hc₀ : 0 < c) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ G₀ > 0, ∃ L > 0, ∃ Cγ > 0, ∃ Cr > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let t := uEps eps
        let d := cEps c eps
        let a := d^2
        let b := 1-a
        let m := 1/(2*b)
        let β := 2-alphaC d
        let K := (curveCoeffEps c Λ eps)^b
        let VC := fun u : ℝ => -(K*|u|^β)
        let uC := fun W : ℝ => -(|W|/K)^(1/β)
        let δ₁ := RiiEps.energyOne m
        let δ₂ := RiiEps.energyTwo m
        let S := firstStrip c Λ uIn eps
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        ∀ {P D G : Set (ℝ × ℝ)}, S ⊆ P → IsBPast P D → IsBPast P G → G ⊆ D →
        let T := S ∩ D
        let W := S ∩ G
        let E := F '' T
        let Etest := F '' W
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θC := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let Φ := phiA d Λ θC φC ∘ w
        let ψ := fun q => φ (w q)-Φ q
        let f := partialU E ψ
        let g := partialV E ψ
        let γ := Model2.renormLapse D Ω r
        let Q := fun p : ℝ × ℝ =>
          {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
        uIn < t → MapsTo Prod.fst D (Icc uIn t) →
        IsDoubleNullSolution 2 Λ D Ω r φ →
        UniqueDiffOn ℝ S → UniqueDiffOn ℝ T → E ⊆ closure (interior E) →
        (∀ u ∈ Icc uIn t, let z := (u,vCurve d Λ u)
          z ∈ T ∧ u ≤ z.2 ∧ 0 < r z ∧ 1/4 ≤ partialV D r z ∧
          |partialU D φ z-(-d/u)*(1-Real.sqrt (z.2/u))| ≤
            A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
          |partialV D φ z-d/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-alphaC d) ∧
          abs (θC z.2^2*partialV D r z-d^2/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
          |r z-(z.2+|u|)/2| ≤ A*|u|^3 ∧
          |partialV D r z-1/2| ≤ A*|u|^β ∧
          |partialU D r z+1/2| ≤ A*|u|^2 ∧
          |Real.log (γ z) - (Real.log 2 - 2*a*Real.log (4*Real.sqrt (z.2/u)))| ≤ A*|u|^β) →
        (∀ p ∈ T, 0 < r p) →
        (∀ p ∈ W,
          |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
          |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
        (∀ p ∈ Etest, (∫ V in VC p.1..p.2, (g (p.1,V))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ ∧
          (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
        (∀ p ∈ W,
          |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
          |partialV D r p-dvRA d Λ p| ≤
            (1/2)*|p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) ∧
          |p.1|/4 ≤ r p ∧ Ω p ≤ G₀*|p.1|^a*|p.2|^(-a) ∧
          |r p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ L*|p.1|^2 ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          ∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        (∀ p ∈ Etest, (∫ V in VC p.1..p.2, (g (p.1,V))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^δ₁ ∧
          (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ (1/2)*|p.1|^δ₂) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  let T₀ := 2*Real.sqrt (1+A)
  let L₀ := 4*(1+A)
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hc₁ : c^2 < 1 := by
    rw [hc]
    exact sub_lt_self _ (by positivity)
  obtain ⟨Uφ,hUφ,M₀,hM₀,Hφ⟩ := rr64b1_finiteApproximateInputs c Λ T₀ L₀ hc₁ hΛ hT₀ hL₀
  let M := 2*(n:ℝ)*M₀
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨B,hB,HB⟩ := firstStrip_developmentScalarBulk hn' hΛ hM.le
  obtain ⟨Ug,hUg,Eg,hEg,L,hL,G₀,hG₀,Cγ,hCγ,Cr,hCr,HG⟩ :=
    rr64b1_coveredGeometry_uniform n c Λ A B hn hc hΛ hA hB.le
  obtain ⟨Us,hUs,Es,hEs,HS⟩ :=
    rr64b1_finiteScalarImprovement n c Λ A L L Cr hn' hc hc₀ hΛ hA.le hL.le hL.le hCr.le
  obtain ⟨Ei,hEi,hEi₁,HI⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  let U := min (min Uφ Ug) (min Us 1)
  let E₀ := min Eg (min Es Ei)
  refine ⟨U,lt_min (lt_min hUφ hUg) (lt_min hUs one_pos),E₀,
    lt_min hEg (lt_min hEs hEi),G₀,hG₀,L,hL,Cγ,hCγ,Cr,hCr,?_⟩
  intro eps he uIn hu Ω r φ t d a b m β K VC uC δ₁ δ₂ S F P D G hSP hPD hPG hGD
    T W E Etest w θC φC Φ ψ f g γ Q hIn hMap hD hS hT hCl hCurve hRad
    hWeak hEnergy
  have hu' {C : ℝ} (h : U ≤ C) : uIn ∈ Ico (-C) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' {C : ℝ} (h : E₀ ≤ C) : eps ∈ Ioo (0:ℝ) C := ⟨he.1,he.2.trans_le h⟩
  have hUOne : U ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have heg := he' (min_le_left _ _)
  have hes := he' ((min_le_right _ _).trans (min_le_left _ _))
  have hei := he' ((min_le_right _ _).trans (min_le_right _ _))
  have heOne : eps ∈ Ioc (0:ℝ) 1 := ⟨he.1,hei.2.le.trans hEi₁⟩
  have huφ := hu' ((min_le_left _ _).trans (min_le_left Uφ Ug))
  have hug := hu' ((min_le_left _ _).trans (min_le_right Uφ Ug))
  have hus := hu' ((min_le_right _ _).trans (min_le_left Us 1))
  obtain ⟨ha,ha₁,hmlo,hmhi,_⟩ := HI c hc eps ⟨hei.1.le,hei.2.le⟩
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb := sub_pos.mpr ha₁
  have ht := uEps_neg he.1
  have hβ := (Riid288.curveC_exponents ha ha₁).2.1
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha₁
  have hPastE : ∀ p ∈ E, Q p ⊆ E := firstStrip_powerPastStable hΛ he.1 ha ha₁ hPD hSP
  have hPastTest : ∀ p ∈ Etest, Q p ⊆ Etest := firstStrip_powerPastStable hΛ he.1 ha ha₁ hPG hSP
  have hWE : Etest ⊆ E := image_mono (fun _ hp => ⟨hp.1,hGD hp.2⟩)
  have hPastW := rr64b1_coveredPhysicalPast hΛ he.1 hd hPG hSP
  have hNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hd q hq.1
  let Efull := F '' S
  let Mstrip := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
  have hShape : Efull = Mstrip := firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hSub : E ⊆ Efull := image_mono inter_subset_left
  have hEnergyRows := rr64b1_coveredWeakEnergyFibers ht hK hβ
    (hShape ▸ (hWE.trans hSub)) hPastTest hEnergy
  have hDiff : UniqueDiffOn ℝ E :=
    (negativePowerChart_nullReparam hb hNeg 2).uniqueDiffOn_image (by norm_num) hT
  have hu₁ : -1 ≤ uIn := (neg_le_neg hUOne).trans hu.1
  have hDphi := hD.2.2.2.2.1
  have hDr := hD.2.2.2.1.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hAmbient : ∀ u ∈ Icc uIn t, let z := (u,vCurve d Λ u)
      z ∈ D ∧ u ≤ z.2 ∧ 0 < r z ∧ 1/4 ≤ partialV D r z ∧
      |partialU D φ z-(-d/u)*(1-Real.sqrt (z.2/u))| ≤
        A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
      |partialV D φ z-d/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-alphaC d) ∧
      abs (θC z.2^2*partialV D r z-d^2/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) := by
    intro u hu'
    obtain ⟨hz,huv,hrz,hν,hφu,hφv,hθ,_,_,_,_⟩ := hCurve u hu'
    exact ⟨hz.2,huv,hrz,hν,hφu,hφv,hθ⟩
  obtain ⟨hθR,hφR,hθ,hφ⟩ := rr64b1_finiteTraceWeights hΛ (sq_pos_of_ne_zero hd) ha₁ hIn ht
    hu₁ hA.le hD.2.1 hDr hDphi hAmbient
  obtain ⟨hPhys,hGradPhys⟩ := Hφ eps heOne uIn huφ ha hIn hS θC φC hθR hφR hθ hφ
  obtain ⟨hΦ,hGrad⟩ := rr64b1_finitePowerGradient hΛ he.1 hn' hM₀.le ha ha₁ hmhi
    hS hSub hDiff hPhys (fun p hp => ⟨(hGradPhys p hp).1,(hGradPhys p hp).2.1⟩)
  have hBulk (p : ℝ × ℝ) (hp : p ∈ W) :
      (∫ x in p.1..uCurve d Λ p.2, ∫ v in vCurve d Λ x..p.2,
        |partialU D φ (x,v)*partialV D φ (x,v)|) ≤ B*|p.1|^β := by
    have hq : F p ∈ Etest := mem_image_of_mem _ hp
    have hx : |p.1| ≤ 1 := by
      rw [abs_of_neg (hp.1.1.2.1.trans_lt ht)]
      exact (neg_le.mp (hu.1.trans hp.1.1.1)).trans hUOne
    exact HB he.1 ha ha₁ (by linarith only [hmlo,hn']) hmhi hPD hSP hD hT hΦ
      p ⟨hp.1,hGD hp.2⟩ hx (fun q hmem => hGrad q (hWE (hPastTest _ hq hmem)))
      (hEnergyRows _ hq).1 (hEnergyRows _ hq).2
  have hCurveD (x : ℝ) (hx : x ∈ Icc uIn t) : (x,vCurve d Λ x) ∈ D :=
    (hCurve x hx).1.2
  have hTrace (u : ℝ) (hu' : u ∈ Icc uIn t) :
      let v := vCurve d Λ u
      abs ((Model2.renormDvPhi D r φ (u,v))^2 * partialV D r (u,v) - a / |v|) ≤
        A*(|u|^β*|v|^(-1:ℝ)) ∧
      |r (u,v)-(v-u)/2| ≤ A*|u|^(3:ℕ) ∧
      |Real.log (γ (u,v)) -
        (Real.log 2 - 2 * a * Real.log (4 * Real.sqrt (v/u)))| ≤ A*|u|^β ∧
      |partialV D r (u,v)-1/2| ≤ A*|u|^β ∧
      |partialU D r (u,v)+1/2| ≤ A*|u|^(2:ℕ) := by
    obtain ⟨_,_,_,_,_,_,hθ,hR,hν,hRu,hγ⟩ := hCurve u hu'
    have hu₀ := hu'.2.trans_lt ht
    have hθEq : θC (vCurve d Λ u) = Model2.renormDvPhi D r φ (u,vCurve d Λ u) := by
      dsimp only [θC,Model2.renormDvPhi]
      rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ hu₀]
    rw [hθEq] at hθ
    exact ⟨hθ,by simpa only [abs_of_neg hu₀,sub_eq_add_neg] using hR,hγ,hν,hRu⟩
  have hRows := HG eps heg uIn hug Ω r φ inter_subset_left
    (fun _ hp => hGD hp.2) hPastW hIn hMap hCurveD hD hTrace hWeak hBulk
  refine ⟨fun p hp => ⟨(hRows p hp).2.2.2.2.2.1,(hRows p hp).2.2.2.2.2.2.2,
    (hRows p hp).1,(hRows p hp).2.2.2.1,(hRows p hp).2.1,
    (hRows p hp).2.2.1,(hRows p hp).2.2.2.2.1,(hRows p hp).2.2.2.2.2.2.1⟩,?_⟩
  have hSolT := Model2.isDoubleNullSolution_mono hD (inter_subset_right : T ⊆ D) hT
  have hChartRows := rr64b1_coveredPowerRadiusRows (L := L) (Cr := Cr) hΛ he.1 hd ha₁
    (fun (_ : ℝ × ℝ) hp => ⟨hp.1,hGD hp.2⟩ : W ⊆ T)
    (inter_subset_left : T ⊆ S) inter_subset_right hT
    (hD.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => ⟨(hRows p hp).1,(hRows p hp).2.1,(hRows p hp).2.2.1,
      (hRows p hp).2.2.2.2.2.2.1⟩)
  intro p hp
  exact HS eps hes uIn hus Ω r φ (inter_subset_left : T ⊆ S) inter_subset_right
    hIn hD.2.1 hDr hDphi (fun u hu' => by
      obtain ⟨hz,huv,hrz,hν,hφu,hφv,hθ,hR,hν',_,_⟩ := hCurve u hu'
      exact ⟨hz,huv,hrz,hν,hφu,hφv,hθ,hR,hν'⟩) hSolT hRad hCl hPastE
    p (hWE hp) (fun q hq => hChartRows q (hPastTest p hp hq))
    (hEnergyRows p hp).1 (hEnergyRows p hp).2

end CriticalCollapse.RrChainD
