module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteBootstrapGeometry
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredEnergy
public import CriticalCollapse.Proofs.RrChainD.FirstStripMixedCoveredDomains
public import CriticalCollapse.Proofs.EpsChainB.FirstStripMixedSweep
public import CriticalCollapse.Proofs.EpsChainB.FirstStripGeometricContinuity
public import CriticalCollapse.Proofs.EpsChainB.FirstStripGeometricSublevels
public import CriticalCollapse.Proofs.EpsChainB.FirstStripClippedInitial
public import CriticalCollapse.Proofs.EpsChainB.FirstStripBootstrapInitial

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory NCData Elem EpsChainB RrChainC Geom Riixi300 LocRi191 DoubleNull Rrx294 Gcc258

/-- RR64B-CLOSE §3, GT-CONT §2.9. The prescribed mixed sweep reaches
the full negative first strip with the energy bounds and relative
radius and lapse bounds from the finite matching data. -/
theorem rr64b1_finiteMixedSweepGeometry
    (n : ℕ) (c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*(n:ℝ)))
    (hc₀ : 0 < c) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ G₀ > 0, ∃ L > 0, ∃ Cγ > 0, ∃ Cr > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0, ∀ X η : ℝ,
        let t := uEps eps
        let d := cEps c eps
        let I := regionIEps uIn t c Λ eps
        let S := firstStrip c Λ uIn eps
        let P := kM uIn t X
        let vCap := vCurveEps c Λ eps t
        uIn < t → vCap ≤ X →
        ∀ (a₀ : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ω₀ r₀ φ₀ →
        ∀ M : BackwardDevelopment 3 Λ P (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment M → I ⊆ M.domain →
        (∀ u ∈ Icc uIn t, let z := (u,vCurve d Λ u)
          let ν := partialV M.domain M.radius z
          let θ := Model2.renormDvPhi M.domain M.radius M.scalar z
          let β := 2-alphaC d
          1/4 ≤ ν ∧
          |partialU M.domain M.scalar z-(-d/u)*(1-Real.sqrt (z.2/u))| ≤
            A*|u|^(1-alphaC d+alphaC d/(2*d^2)) ∧
          |partialV M.domain M.scalar z-d/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-alphaC d) ∧
          abs (θ^2*ν-d^2 / |z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
          |M.radius z-(z.2-u)/2| ≤ A*|u|^3 ∧
          |ν-1/2| ≤ A*|u|^β ∧
          |partialU M.domain M.radius z+1/2| ≤ A*|u|^2 ∧
          |Real.log (M.lapse z/ν) - (Real.log 2 - 2*d^2*Real.log (4*Real.sqrt (z.2/u)))| ≤ A*|u|^β) →
        (∀ p ∈ I, (p.2-p.1)/4 ≤ M.radius p) →
        let a := d^2
        let b := 1-a
        let m := 1/(2*b)
        let β := 2-alphaC d
        let K := (curveCoeffEps c Λ eps)^b
        let VC := fun u : ℝ => -(K*|u|^β)
        let uC := fun W : ℝ => -(|W|/K)^(1/β)
        let D := M.domain
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        let E := F '' (S ∩ D)
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θ := fun v => Real.sqrt (M.radius (uCurve d Λ v,v)) *
          partialV D M.scalar (uCurve d Λ v,v)/partialV D M.radius (uCurve d Λ v,v)
        let φC := fun u => M.scalar (u,vCurve d Λ u)
        let ψ := fun q => M.scalar (w q)-phiA d Λ θ φC (w q)
        let f := partialU E ψ
        let g := partialV E ψ
        kM uIn t vCap ⊆ D ∧ S ⊆ D ∧ UniqueDiffOn ℝ S ∧
          (∀ p ∈ S,
            |Model2.renormLapse D M.lapse M.radius p-gammaA d Λ p| ≤
              |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
            |partialV D M.radius p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) ∧
            |p.1|/4 ≤ M.radius p ∧ M.lapse p ≤ G₀*|p.1|^a*|p.2|^(-a) ∧
            |M.radius p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧
            |partialU D M.radius p+1/2| ≤ L*|p.1|^2 ∧
            |Model2.renormLapse D M.lapse M.radius p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
            ∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D M.radius p = dvRA d Λ p*(1+e)) ∧
          ∀ p ∈ S, let q := F p
            let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
            (∫ V in VC q.1..q.2, (g (q.1,V))^2) +
              (∫ z in Q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^(RiiEps.energyOne m) ∧
            (∫ x in q.1..uC q.2, |x|^a*(f (x,q.2))^2) ≤ (1/2)*|p.1|^(RiiEps.energyTwo m) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨UB,hUB,EB,hEB,G₀,hG₀,L,hL,Cγ,hCγ,Cr,hCr,HB⟩ := rr64b1_finiteCoveredBootstrapGeometry n c Λ A hn hc hc₀ hΛ hA
  obtain ⟨UC,hUC,HC⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨US,hUS,HS⟩ := firstStrip_mixedSweep_of_localBounds hΛ
  obtain ⟨UD,hUD,HD⟩ := rr64b1_mixedCoveredDomains hΛ
  obtain ⟨UI,hUI,EI,hEI,HI⟩ := firstStrip_clippedInitialCoefficients n c Λ A hn' hc hΛ hA
  obtain ⟨UG,hUG,EG,hEG,HG⟩ := firstStrip_bootstrapCoefficientSublevels n c Λ hn' hc hΛ
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  obtain ⟨UT,hUT,HT⟩ := firstStrip_continuationBoundary hΛ
  let U := min UB (min UC (min US (min UD (min UI (min UG UT)))))
  let E₀ := min EB (min EI (min EG EW))
  refine ⟨U,lt_min hUB (lt_min hUC (lt_min hUS (lt_min hUD (lt_min hUI (lt_min hUG hUT))))),
    E₀,lt_min hEB (lt_min hEI (lt_min hEG hEW)),G₀,hG₀,L,hL,Cγ,hCγ,Cr,hCr,?_⟩
  intro eps he uIn hu X η t d I S P vCap hIn hCap a₀ XL Ω₀ r₀ φ₀ hMix M hMax hI hData hIRad
  have uSmall {x : ℝ} (hx : U ≤ x) : uIn ∈ Ico (-x) 0 :=
    ⟨(neg_le_neg hx).trans hu.1,hu.2⟩
  have eSmall {x : ℝ} (hx : E₀ ≤ x) : eps ∈ Ioo (0:ℝ) x :=
    ⟨he.1,he.2.trans_le hx⟩
  have huB := uSmall (show U ≤ UB from min_le_left _ _)
  have huC := uSmall (show U ≤ UC from (min_le_right _ _).trans (min_le_left _ _))
  have huS := uSmall (show U ≤ US from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huD := uSmall (show U ≤ UD from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have huI := uSmall (show U ≤ UI from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have huG := uSmall (show U ≤ UG from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have heB := eSmall (show E₀ ≤ EB from min_le_left _ _)
  have heI := eSmall (show E₀ ≤ EI from (min_le_right _ _).trans (min_le_left _ _))
  have heG := eSmall (show E₀ ≤ EG from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heW := eSmall (show E₀ ≤ EW from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ha,ha₁,_,_,_⟩ := HW c hc eps ⟨heW.1.le,heW.2.le⟩
  have ha₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have ht := uEps_neg he.1
  obtain ⟨hUnion,hMeet,hIc,hCompact,_,hPast⟩ := HC c eps he.1 ha uIn huC X hCap
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  have hSP : S ⊆ P := subset_union_right.trans hPast.1
  have hSol : IsDoubleNullSolution 2 Λ M.domain M.lapse M.radius M.scalar := by
    obtain ⟨_,hD,hΩ,hr,hφ,hpos,hEq⟩ := M.solution
    exact ⟨by norm_num,hD,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
      hφ.of_le (by norm_num),hpos,hEq⟩
  have hCurveS (u : ℝ) (hu : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ I ∩ S := by
    rw [hMeet]
    exact ⟨hu.1,hu.2,congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps).symm u⟩
  have hInitialGeom (p : ℝ × ℝ) (hp : p ∈ curveEps uIn t c Λ eps) :
      1/4 ≤ partialV M.domain M.radius p ∧
      |p.1|^(-(2-alphaC d)/2)*(|p.2|^(d^2)*|p.1|^(-d^2)+|p.1|^2) *
        |M.lapse p/max (partialV M.domain M.radius p) (1/8)-gammaA d Λ p| ≤ 1/2 ∧
      |p.1|^(-(2-alphaC d)/2)*(1+|p.1|^(d^2+2)*|p.2|^(-d^2))⁻¹ *
        |partialV M.domain M.radius p-dvRA d Λ p| ≤ 1/2 := by
    have hpEq : (p.1,vCurve d Λ p.1) = p :=
      Prod.ext rfl ((Eps290.vCurveEps_eq_vCurve c Λ eps).symm ▸ hp.2.2.symm)
    have hRows := hData p.1 ⟨hp.1,hp.2.1⟩
    dsimp only at hRows
    refine HI eps heI uIn huI p hp (M.lapse p) (partialV M.domain M.radius p)
      (hSol.2.2.2.2.2.1 p (hI (show p ∈ I ∩ S from hMeet.symm ▸ hp).1)) ?_ ?_
    · rw [← hpEq]
      exact hRows.2.2.2.2.2.1
    · rw [← hpEq]
      exact hRows.2.2.2.2.2.2.2
  have hCurveD (u : ℝ) (hu : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ M.domain ∧ 0 < M.radius (u,vCurve d Λ u) ∧
      0 < partialV M.domain M.radius (u,vCurve d Λ u) := by
    have hCS := hCurveS u hu
    have hp := hI hCS.1
    obtain ⟨_,hAbove⟩ := HT c eps he.1 ha uIn (uSmall (show U ≤ UT from (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))) hIn
    have hAbove' := hAbove _ hCS.2
    have hInit := hInitialGeom _ (hMeet ▸ hCS)
    exact ⟨hp,M.positive _ hp hAbove'.ne,by linarith only [hInit.1]⟩
  obtain ⟨hTime,hS,hT,hCl,hRad⟩ := HD c eps he.1 ha ha₁ uIn huD X hIn hSP M hCurveD
  let D := M.domain
  let T := S ∩ D
  let a := d^2
  let b := 1-a
  let m := 1/(2*b)
  let β := 2-alphaC d
  let K := (curveCoeffEps c Λ eps)^b
  let VC := fun u : ℝ => -(K*|u|^β)
  let uC := fun W : ℝ => -(|W|/K)^(1/β)
  let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
  let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
  let E := F '' T
  let θC := fun v => Real.sqrt (M.radius (uCurve d Λ v,v)) *
    partialV D M.scalar (uCurve d Λ v,v) / partialV D M.radius (uCurve d Λ v,v)
  let φC := fun u => M.scalar (u,vCurve d Λ u)
  let Φ := phiA d Λ θC φC ∘ w
  let ψ := fun q => M.scalar (w q)-Φ q
  let f := partialU E ψ
  let g := partialV E ψ
  let Q := fun p : ℝ × ℝ =>
    {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
  let δ₁ := RiiEps.energyOne m
  let δ₂ := RiiEps.energyTwo m
  let B₁ := fun p : ℝ × ℝ =>
    (∫ V in VC p.1..p.2, (g (p.1,V))^2) + (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume))
  let B₂ := fun p : ℝ × ℝ => ∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2
  let W := fun p : ℝ × ℝ => (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
  let R := fun p : ℝ × ℝ => 1+|p.1|^(a+2)*|p.2|^(-a)
  let ν := partialV D M.radius
  let γc := fun p => M.lapse p / max (ν p) (1/8)
  let q : Fin 4 → (ℝ × ℝ) → ℝ :=
    ![(fun p => B₁ (F p)/|p.1|^δ₁), (fun p => B₂ (F p)/|p.1|^δ₂),
      (fun p => |p.1|^(-β/2)*(W p)⁻¹*|γc p-gammaA d Λ p|),
      (fun p => |p.1|^(-β/2)*(R p)⁻¹*|ν p-dvRA d Λ p|)]
  obtain ⟨hCont₁,hCont₂⟩ := firstStrip_coveredEnergyContinuity hΛ he.1 hIn ha ha₁ hSol
    M.relativeOpen M.past δ₁ δ₂ hSP hCurveD
  have hGeom := firstStrip_bootstrapCoefficientContinuity (c := c) (eps := eps) (uIn := uIn)
    hΛ he.1 ha₀ ha₁ hSol (inter_subset_right : T ⊆ D) (inter_subset_left : T ⊆ S)
  have hCont : ∀ i, ContinuousOn (q i) (D ∩ S) := by
    rw [inter_comm D S]
    intro i
    fin_cases i
    · exact hCont₁
    · exact hCont₂
    · change ContinuousOn (fun p => |p.1|^(-β/2)*(W p)⁻¹*|γc p-gammaA d Λ p|) T
      simpa only [W,inv_inv] using hGeom.1
    · exact hGeom.2.1
  have hInit : ∀ i, ∀ p ∈ curveEps uIn t c Λ eps, q i p ≤ 1 := by
    intro i p hp
    have hIE := firstStrip_bootstrapInitialEnergy hΛ ha ha₁ (hp.2.1.trans_lt ht) f g
    have hB₁ : B₁ (F p) = 0 := by simpa only [B₁,F,← hp.2.2] using hIE.1
    have hB₂ : B₂ (F p) = 0 := by simpa only [B₂,F,← hp.2.2] using hIE.2
    have hg := hInitialGeom p hp
    fin_cases i
    · change B₁ (F p)/|p.1|^δ₁ ≤ 1
      rw [hB₁,zero_div]
      norm_num
    · change B₂ (F p)/|p.1|^δ₂ ≤ 1
      rw [hB₂,zero_div]
      norm_num
    · change |p.1|^(-β/2)*(W p)⁻¹*|γc p-gammaA d Λ p| ≤ 1
      exact (by simpa only [W,inv_inv] using hg.2.1 :
        |p.1|^(-β/2)*(W p)⁻¹*|γc p-gammaA d Λ p| ≤ 1/2).trans (by norm_num)
    · exact hg.2.2.trans (by norm_num)
  obtain ⟨M₀,hM₀⟩ := hIc.bddAbove_image (M.solution.2.2.1.continuousOn.mono hI)
  have hStep (G : Set (ℝ × ℝ)) (hPG : IsBPast P G) (hGD : G ⊆ D)
      (hWeak : ∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1) :
      (∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1/2) ∧
      (∀ p ∈ G ∩ S,
        |Model2.renormLapse D M.lapse M.radius p-gammaA d Λ p| ≤
          |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D M.radius p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) ∧
        |p.1|/4 ≤ M.radius p ∧ M.lapse p ≤ G₀*|p.1|^a*|p.2|^(-a) ∧
        |M.radius p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧
        |partialU D M.radius p+1/2| ≤ L*|p.1|^2 ∧
        |Model2.renormLapse D M.lapse M.radius p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
        ∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D M.radius p = dvRA d Λ p*(1+e)) := by
    have hCoeff (p : ℝ × ℝ) (hp : p ∈ S ∩ G) :=
      HG eps heG uIn huG p hp.1 (M.lapse p) (ν p)
        (hWeak 2 p ⟨hp.2,hp.1⟩) (hWeak 3 p ⟨hp.2,hp.1⟩)
    have hPow (x : ℝ) (hx : x < 0) (δ : ℝ) : 0 < |x|^δ :=
      Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) δ
    have hEweak (p : ℝ × ℝ) (hp : p ∈ F '' (S ∩ G)) :
        B₁ p ≤ |p.1|^δ₁ ∧ B₂ p ≤ |p.1|^δ₂ := by
      obtain ⟨x,hx,rfl⟩ := hp
      have hx' := hx.1.1.2.1.trans_lt ht
      refine ⟨?_,?_⟩
      · simpa only [F,one_mul] using
          (div_le_iff₀ (hPow x.1 hx' δ₁)).mp (hWeak 0 x ⟨hx.2,hx.1⟩)
      · simpa only [F,one_mul] using
          (div_le_iff₀ (hPow x.1 hx' δ₂)).mp (hWeak 1 x ⟨hx.2,hx.1⟩)
    have hLocal := HB eps heB uIn huB M.lapse M.radius M.scalar hSP M.past hPG hGD
      hIn hTime hSol hS hT hCl (fun u hu' => by
        let z := (u,vCurve d Λ u)
        have hz := hCurveD u hu'
        have hzS := (hCurveS u hu').2
        obtain ⟨hν,hU,hV,hθ,hR,hRv,hRu,hγ⟩ := hData u hu'
        have hu₀ := hu'.2.trans_lt ht
        have huV : u ≤ z.2 := (hCurveS u hu').1.2.2.1
        have hθEq : θC z.2 = Model2.renormDvPhi D M.radius M.scalar z := by
          dsimp only [θC,z,Model2.renormDvPhi]
          rw [Riid288.uCurve_vCurve ha₀ hΛ hu₀]
        refine ⟨⟨hzS,hz.1⟩,huV,hz.2.1,hν,hU,hV,?_,?_,hRv,hRu,hγ⟩
        · change abs ((θC z.2)^2*partialV D M.radius z-d^2/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ))
          rwa [hθEq]
        · simpa only [abs_of_neg hu₀,sub_eq_add_neg] using hR)
      hRad (fun p hp => (hCoeff p hp).2.2) hEweak
    refine ⟨?_,fun p hp => ?_⟩
    · intro i p hp
      have hp' : p ∈ S ∩ G := ⟨hp.2,hp.1⟩
      have hx := abs_pos.mpr (hp.2.1.2.1.trans_lt ht).ne
      have hWpos : 0 < W p := by dsimp [W]; positivity
      have hRpos : 0 < R p := by dsimp [R]; positivity
      have hE := hLocal.2 (F p) (mem_image_of_mem F hp')
      have hG := hLocal.1 p hp'
      fin_cases i
      · exact (div_le_iff₀ (Real.rpow_pos_of_pos hx δ₁)).mpr hE.1
      · exact (div_le_iff₀ (Real.rpow_pos_of_pos hx δ₂)).mpr hE.2
      · change |p.1|^(-β/2)*(W p)⁻¹*|γc p-gammaA d Λ p| ≤ 1/2
        dsimp only [γc]
        rw [(hCoeff p hp').2.1,neg_div]
        exact (RiiOwnerA.normalized_source_bound_iff hx hWpos).mpr hG.1
      · change |p.1|^(-β/2)*(R p)⁻¹*|ν p-dvRA d Λ p| ≤ 1/2
        rw [neg_div]
        exact (RiiOwnerA.normalized_source_bound_iff hx hRpos).mpr hG.2.1
    · have hp' : p ∈ S ∩ G := ⟨hp.2,hp.1⟩
      exact ⟨(hCoeff p hp').2.2.1,(hCoeff p hp').2.2.2,(hLocal.1 p hp').2.2⟩
  have hSweep := HS c eps he.1 ha uIn huS X η hIn hCap a₀ XL Ω₀ r₀ φ₀ hMix M hMax hI
    q M₀ G₀ hG₀.le hCont (fun p hp => ⟨hIRad p hp,hM₀ (mem_image_of_mem _ hp)⟩) hInit (by
      intro G _ hPG _ hGD hWeak
      have hResult := hStep G hPG (hGD.trans inter_subset_left) hWeak
      exact ⟨hResult.1,fun p hp => ⟨(hResult.2 p hp).2.2.1,(hResult.2 p hp).2.2.2.1⟩⟩)
  have hAll := hStep (I ∪ S) hPast (hUnion ▸ hSweep.1)
    (fun i p hp => (hSweep.2.1 i p hp.2).trans (by norm_num))
  have hCovered : S ⊆ D := subset_union_right.trans (show I ∪ S ⊆ D from hUnion ▸ hSweep.1)
  refine ⟨hSweep.1,hCovered,hS,fun p hp => hAll.2 p ⟨Or.inr hp,hp⟩,?_⟩
  intro p hp
  have hx := abs_pos.mpr (hp.1.2.1.trans_lt ht).ne
  have h₁ := hSweep.2.1 0 p hp
  have h₂ := hSweep.2.1 1 p hp
  exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hx δ₁)).mp h₁,
    (div_le_iff₀ (Real.rpow_pos_of_pos hx δ₂)).mp h₂⟩

end CriticalCollapse.RrChainD
