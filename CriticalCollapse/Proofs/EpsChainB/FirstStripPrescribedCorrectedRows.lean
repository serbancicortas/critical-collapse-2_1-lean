module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedCorrectedPointwise
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory B0 B0x287 Elem GammaCe BnChainA Geom Gcc258 LocRi191 Rrx294 NCData
  RrChainC Riixi300 RrChainD RrChainB MiscBGB NonColl Ri211

/-- RIIE1-CLOSE §1.2 (E4), first radial scalar derivative. The ratio
of the outgoing scalar and radius derivatives is bounded at fixed
incoming time by the first-order rows alone. -/
theorem firstStrip_bondiFirstScalarFromPointwise
    {x W a m C L rV φV : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hW : 0 ≤ W) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hL : 0 < L)
    (hr : L*(x^(a+2)+W^(2*m-1)) ≤ rV)
    (hφ : |φV| ≤ C*(W^(m-1)*x^(-(1/2):ℝ)+x^(a+1))) :
    |φV/rV| ≤ (2*C/L)*(x⁻¹/x^3) := by
  have hWeight : W^(m-1) ≤ 1+W^(2*m-1) := by
    rcases le_or_gt W 1 with h | h
    · exact (Real.rpow_le_one hW h (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hW _))
    · exact (Real.rpow_le_rpow_of_exponent_le h.le (show m-1 ≤ 2*m-1 by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hxInv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx1
  have hxHalf : x^(-(1/2):ℝ) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hx hx1
    norm_num
  have hxPower : x^(a+1) ≤ 1 := Real.rpow_le_one hx.le hx1 (by linarith)
  have hxCube : x^3 ≤ x^(a+2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num; linarith)
  let Y := W^(2*m-1)
  have hY : 0 ≤ Y := Real.rpow_nonneg hW _
  have hNum : |φV| ≤ (2*C)*x⁻¹*(1+Y) := by
    have hProd := mul_le_mul hWeight hxHalf (Real.rpow_nonneg hx.le _) (by positivity)
    have hExtra : 1 ≤ (1+Y)*x⁻¹ := by
      have hOne : (1:ℝ) ≤ 1+Y := le_add_of_nonneg_right hY
      simpa only [one_mul] using (mul_le_mul hOne hxInv zero_le_one (by positivity))
    calc
      _ ≤ _ := hφ
      _ ≤ C*(2*((1+Y)*x⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        linarith only [hProd,hxPower,hExtra]
      _ = _ := by ring
  have hSlope : 0 < rV := (mul_pos hL (add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos hx _) hY)).trans_le hr
  have hDen : L*(x^3*(1+Y)) ≤ rV := by
    apply (mul_le_mul_of_nonneg_left _ hL.le).trans hr
    have hCubeOne : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx.le hx1 3
    calc
      _ = x^3+x^3*Y := by ring
      _ ≤ x^(a+2)+1*Y := add_le_add hxCube (mul_le_mul_of_nonneg_right hCubeOne hY)
      _ = _ := by rw [one_mul]
  rw [abs_div,abs_of_pos hSlope]
  apply (div_le_iff₀ hSlope).mpr
  calc
    _ ≤ (2*C)*x⁻¹*(1+Y) := hNum
    _ = (2*C/L)*(x⁻¹/x^3)*(L*(x^3*(1+Y))) := by
      field_simp [hL.ne',hx.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)

/-- P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RIIE1-CLOSE §1.2 (E1–E2). The prescribed maximal mixed development from
each standing background realizes the corrected first-strip energy and
pointwise estimates on a common chart, with the exact signed anomaly
from its prescribed cone and the physical matching data. The outgoing
rows also bound the first scalar radial derivative on the fixed cone. -/
theorem firstStrip_prescribedCorrectedRows
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cγ > 0, ∃ Cr > 0, ∃ Cu > 0, ∃ Cφ > 0,
    ∃ Cdata > 0, ∃ C > 0, ∃ lo > 0, ∃ hi > 0, ∃ gl > 0, ∃ gh > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          let RI := regionIEps uIn a (b0c n) Λ eps
          RI ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar ∧
          HasCenterData RI (phiCenterLog (cEps (b0c n) eps)) d.lapse d.radius d.scalar ∧
          (∃ M > 0, ∀ p ∈ RI, (p.2-p.1)/2 ≤ d.radius p ∧ d.lapse p ≤ M) ∧
          let P₀ := kM uIn a vEnd
          let S := firstStrip (b0c n) Λ uIn eps
          let cε := cEps (b0c n) eps
          P₀ ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          (∀ p ∈ S,
            |d.radius p-|p.1|/2| ≤ Cr*|p.1|^(cε^2+2) ∧
            |partialU S d.radius p+1/2| ≤ Cu*|p.1|^2 ∧
            abs (partialU S d.scalar p-cε/|p.1|) ≤ Cφ*|p.1|^(1-alphaC cε) ∧
            |(d.lapse p/partialV S d.radius p)/gammaA cε Λ p-1| ≤ Cγ*|p.1|^(2-alphaC cε)) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) ∧
          (∀ p ∈ S,
            |Model2.renormLapse d.domain d.lapse d.radius p/gammaA cε Λ p-1| ≤
              C*|p.1|^(2-alphaC cε) ∧
            ∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC cε) ∧
              partialV d.domain d.radius p = dvRA cε Λ p*(1+e)) ∧
          (∀ p ∈ RI, (p.2-p.1)/4 ≤ d.radius p ∧ 1/4 ≤ partialV d.domain d.radius p) ∧
          (∀ u ∈ Icc uIn a,
            let p := (u,vCurve cε Λ u)
            let α := alphaC cε
            let ν := partialV d.domain d.radius p
            let θ := Real.sqrt (d.radius p)*partialV d.domain d.scalar p/ν
            p ∈ RI ∧
            |d.scalar p-(-cε*Real.log (-u)-2*cε*Real.log (1/2*(1+Real.sqrt (p.2/u))))| ≤
              Cdata*|u|^(2-α+α/(2*cε^2)) ∧
            |partialU d.domain d.scalar p-(-cε/u)*(1-Real.sqrt (p.2/u))| ≤
              Cdata*|u|^(1-α+α/(2*cε^2)) ∧
            |partialV d.domain d.scalar p-cε/(|p.2|+Real.sqrt (u*p.2))| ≤ Cdata*|u|^(1-α) ∧
            abs (θ^2*ν-cε^2/|p.2|) ≤ Cdata*(|u|^(2-α)*|p.2|^(-1:ℝ)) ∧
            |d.radius p-(p.2-u)/2| ≤ Cdata*|u|^3 ∧
            |partialU d.domain d.radius p+1/2| ≤ Cdata*|u|^2 ∧
            |ν-1/2| ≤ Cdata*|u|^(2-α) ∧
            |Real.log (d.lapse p/ν)-(Real.log 2-2*cε^2*Real.log (4*Real.sqrt (p.2/u)))| ≤
              Cdata*|u|^(2-α)) ∧
          let α := cε^2
          let b := 1-α
          let m := 1/(2*b)
          let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
          let P := F '' S
          let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
          let ρ := d.radius ∘ w
          let Φ := d.scalar ∘ w
          let O := fun q => d.lapse (w q)/(b*(-(w q).2)^(b-1))

          ∃ D : NonCollapsingSolutionData a vEnd eps Λ,
            D.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0) uIn ∧
            HasCenterData D.domain (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi ∧
            let V := firstStripPowerV (b0c n) eps
            let v := outgoingPowerInverse (firstStripIndex (b0c n) eps)
            let H := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,x))
            let E := fun W => if V a < W then H (v W) else H (v (V a))
            let g := renormalizedV E (V vEnd)
            ∃ left < V a,
              let J := Icc left (V vEnd)
              let gi := Function.invFunOn g J
              let F' := fun q : ℝ × ℝ => (q.1,g q.2)
              let P' := F' '' P
              let w' := fun q : ℝ × ℝ => (q.1,gi q.2)
              let O' := fun q => O (w' q)*Real.exp (-E (gi q.2))
              let ρ' := ρ ∘ w'
              let Φ' := Φ ∘ w'
              let β := 2-alphaC cε
              let k := (curveCoeffEps (b0c n) Λ eps)^b
              let VC := fun u : ℝ => -(k*|u|^β)
              let uC := fun W : ℝ => -(|W|/k)^(1/β)
              let θ := fun x => Real.sqrt (d.radius (uCurve cε Λ x,x))*
                partialV d.domain d.scalar (uCurve cε Λ x,x)/partialV d.domain d.radius (uCurve cε Λ x,x)
              let φC := fun u => d.scalar (u,vCurve cε Λ u)
              let ψ := fun q => d.scalar (w q)-phiA cε Λ θ φC (w q)
              let K := (2:ℝ)^(2*(n:ℝ))
              ContDiffOn ℝ 1 E J ∧ MapsTo Prod.snd P J ∧ g (V vEnd) = V vEnd ∧
              UniqueDiffOn ℝ P' ∧
              (∀ q ∈ P,
                let Q := {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
                (∫ W in g (VC q.1)..g q.2, (partialV P' (ψ ∘ w') (q.1,W))^2) +
                  (∫ z in F' '' Q, |z.1|⁻¹*(partialV P' (ψ ∘ w') z)^2 ∂(volume.prod volume)) ≤
                    |q.1|^(RiiEps.energyOne m) ∧
                (∫ u in q.1..uC q.2, |u|^α*(partialU P' (ψ ∘ w') (u,g q.2))^2) ≤
                    (1/2:ℝ)*|q.1|^(RiiEps.energyTwo m)) ∧
              (∀ q ∈ P,
                let U := |q.1|
                let W := U^(α+2)+|g q.2|^(2*m-1)
                let G := (U^2+|g q.2|^(2*m-1)*U^(-α))⁻¹
                let uC := uCurve cε Λ (negativePowerChart b⁻¹ q.2)
                |ρ' (F' q)-U/2| ≤ C*U^(α+2) ∧
                |partialU P' ρ' (F' q)+1/2| ≤ C*U^2 ∧
                (lo/(2*K))*W ≤ partialV P' ρ' (F' q) ∧ partialV P' ρ' (F' q) ≤ (2*K*hi)*W ∧
                (lo/2)*U^α ≤ O' (F' q) ∧ O' (F' q) ≤ (2*hi)*U^α ∧
                (gl/K)*G ≤ O' (F' q)/partialV P' ρ' (F' q) ∧
                O' (F' q)/partialV P' ρ' (F' q) ≤ (K*gh)*G ∧
                |partialU P' Φ' (F' q)-cε/U| ≤ C*U^(1-alphaC cε) ∧
                |partialV P' Φ' (F' q)| ≤ C*(|g q.2|^(m-1)*U^(-(1/2):ℝ)+U^(α+1)) ∧
                |partialU P' (partialV P' Φ') (F' q)| ≤
                  C*(|g q.2|^(m-1)*U^(-(3/2):ℝ)+U^α) ∧
                |derivWithin E J q.2| ≤ C*eps ∧
                |partialU P' (fun z => Real.log (O' z)) (F' q)| ≤ C*U^(-1:ℝ) ∧
                |partialU P' (partialU P' ρ') (F' q)| ≤ C*U ∧
                |partialV P' (fun z => Real.log (O' z)) (F' q)| ≤
                  C*(U^(α+1)+|g q.2|^(m-1)*|uC|^(-(1/2):ℝ))) ∧
              ∀ q ∈ P, q.1 = uIn →
                |BdBondi.radial P' ρ' Φ' (F' q)| ≤
                  (2*C/(lo/(2*K)))*(|uIn|⁻¹/|uIn|^3) := by
  obtain ⟨UI,hUI,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,HI⟩ :=
    rr64b1_sourceIncomingRows n hn Λ hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,lo,hlo,hi,hhi,gl,hgl,gh,hgh,_,_,HC⟩ :=
    rr64b1_prescribedCorrectedPointwise hn hΛ
  obtain ⟨Cdata,hCdata,UD,hUD,eD,heD,HD⟩ := rr64b1_prescribedFiniteData hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := strip2G_sourceSeamBetween n hn hΛ
  let UB := bgSourceCutoff hn hΛ
  let U := min (min UI (min UC UD)) (min US (min UB 1))
  refine ⟨U,lt_min (lt_min hUI (lt_min hUC hUD)) (lt_min hUS (lt_min (bgSourceCutoff_pos hn hΛ) one_pos)),
    Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,Cdata,hCdata,C,hC,lo,hlo,hi,hhi,gl,hgl,gh,hgh,?_⟩
  intro uIn hu V0 hV0
  have hUI' : U ≤ UI := (min_le_left _ _).trans (min_le_left _ _)
  have hUdata : U ≤ min UC UD := (min_le_left _ _).trans (min_le_right _ _)
  have hUC' : U ≤ UC := hUdata.trans (min_le_left _ _)
  have hUD' : U ≤ UD := hUdata.trans (min_le_right _ _)
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_left _ _)
  have hUB' : U ≤ UB := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU1 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huCut (L : ℝ) (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans hu.1.le,hu.2⟩
  have huI : uIn ∈ Ioo (-UI) 0 := ⟨(neg_le_neg hUI').trans_lt hu.1,hu.2⟩
  have hu1 : -1 < uIn := (neg_le_neg hU1).trans_lt hu.1
  have huS : |uIn| ≤ US := by rw [abs_of_neg hu.2]; exact neg_le.mp (huCut US hUS').1
  have he1 : 0 < eps1 uIn := by
    have hOne : |uIn| < 1 := by rw [abs_of_neg hu.2]; exact neg_lt.mp hu1
    unfold eps1
    apply one_div_pos.mpr
    exact Real.logb_pos (by norm_num) ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hOne))
  obtain ⟨eI,heI,HI'⟩ := HI uIn huI V0 hV0
  let cap := min (min eI (min eC eD)) (min eS (eps1 uIn))
  refine ⟨cap,lt_min (lt_min heI (lt_min heC heD)) (lt_min heS he1),?_⟩
  intro κ Ωb rb φb hB hExt hCentre eps he a L vEnd
  have heI' : eps ∈ Ioo (0:ℝ) eI := ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have he1' : eps < eps1 uIn :=
    he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heData : cap ≤ min eC eD := (min_le_left _ _).trans (min_le_right _ _)
  have heC' : eps ∈ Ioo (0:ℝ) (min eC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le (heData.trans (min_le_left _ _))) he1'⟩
  have heD' : eps ∈ Ioo (0:ℝ) (min eD (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le (heData.trans (min_le_right _ _))) he1'⟩
  have heS' : eps ≤ eS := he.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hIn : uIn < a := ((bn01_between_iff hu.2 hu1 he.1).mpr he1').1
  obtain ⟨hTop,hBelow,hNeg,_,_⟩ := HS uIn hu.2 huS eps he.1 heS' hIn
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,hCI,
    hSize,hP,hS,hIncoming,hTrace⟩ := HI' κ Ωb rb φb hB hExt hCentre eps heI'
  have hBsol := (nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hB).1
  have hAgree := bnasm_regionI_background_agreement hn hΛ (huCut UB hUB')
    (hBsol 3 (by norm_num)) hCentre
  have hTr (v : ℝ) (hv : v ∈ Icc a vEnd) :
      d.radius (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
      d.scalar (a,v) = (1-eps)*((b0c n/b0c n)*bgSourceScalar hn hΛ uIn (a,v)) := by
    obtain ⟨_,hr,hφ⟩ := hAgree (a,v) ⟨hIn.le,hv.1,hv.2.trans_lt (hBelow.trans hNeg)⟩
    obtain ⟨_,hr',hφ'⟩ := hTrace v hv
    change φb (a,b0Vchart n v) = _ at hφ
    exact ⟨hr'.trans hr,by rw [hφ',hφ,div_self (b0Par_c_pos n hn).ne',one_mul]⟩
  obtain ⟨_,_,hRelative,_,hCorrected⟩ := HC (b0c n) (b0c_sq_eq n hn) uIn (huCut UC hUC')
    eps heC' hIn hTop _ _ _ _ _ _ hMix d hMax hRI hTr (b0Par_c_pos n hn)
  obtain ⟨hDataRadius,hDataRows⟩ := HD (b0c n) (b0c_sq_eq n hn) uIn (huCut UD hUD')
    eps heD' hIn hTop _ _ _ _ _ _ hMix d hMax hRI hTr
  refine ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,
    hCI,hSize,hP,hS,hIncoming,hTrace,hRelative,hDataRadius,hDataRows,?_⟩
  obtain ⟨D,hDomain,hDataCentre,left,hLeft,hAnomaly,hMaps,hAnchor,hUDiff,hEnergies,hRows⟩ := hCorrected
  refine ⟨D,hDomain,hDataCentre,left,hLeft,hAnomaly,hMaps,hAnchor,hUDiff,hEnergies,hRows,?_⟩
  intro q hq hqIn
  let x := |q.1|
  let aSq := (cEps (b0c n) eps)^2
  let m := 1/(2*(1-aSq))
  let K := (2:ℝ)^(2*(n:ℝ))
  have hx : 0 < x := by dsimp [x]; rw [hqIn]; exact abs_pos.mpr hu.2.ne
  have hx1 : x ≤ 1 := by dsimp [x]; rw [hqIn,abs_of_neg hu.2]; linarith only [hu1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := rrP_parameterShifts hc0 hc1 he.1.le (heS'.trans heS16)
  have ha : 3/4 < aSq := hShift.2.2.2.1
  have ha1 : aSq < 1 := hShift.2.2.2.2.1.trans_lt hc1
  have hm : 1 ≤ m := (le_div_iff₀ (show 0 < 2*(1-aSq) by linarith)).mpr (by linarith)
  have hlo' : 0 < lo/(2*K) := by positivity
  have hRow := hRows q hq
  dsimp only at hRow
  obtain ⟨_,_,hSlope,_,_,_,_,_,_,hScalar,_⟩ := hRow
  have hBound := firstStrip_bondiFirstScalarFromPointwise hx hx1 (abs_nonneg _)
    (by linarith only [ha] : 0 ≤ aSq) ha1.le hm hC.le hlo' hSlope hScalar
  exact hBound.trans_eq
    (congrArg (fun t : ℝ => (2*C/(lo/(2*K)))*(|t|⁻¹/|t|^3)) hqIn)

end CriticalCollapse.EpsChainB
