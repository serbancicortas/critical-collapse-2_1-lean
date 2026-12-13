module

public import CriticalCollapse.Proofs.RrChainD.FiniteBackground
public import CriticalCollapse.Proofs.Prio10.PrescribedRR654SeamGeometry
public import CriticalCollapse.Proofs.Prio10.StandingBackgroundSlopes
public import CriticalCollapse.Proofs.Prio10.CoveredPairBounds

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData Prio10 RrChainA RrChainC RrChainD Rrx294

/-- Pointwise form of the prescribed second-strip propagation (arXiv v1 L.2806–2814).
The cutoffs are independent of the seam coefficient. At a given incoming time
only the two traces at its first-strip endpoint enter the bound. -/
theorem exteriorFinite_zeroEdge_from_seam (n : ℕ) (hn : 4 ≤ n) (Λ A eta : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) (heta : 0 ≤ eta) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      ∃ (D : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData D v vE V0),
      ∃ vStar ∈ Ioo v 0, ∃ O G R P : ℝ → ℝ,
        O t = 1 ∧
        (∀ z ∈ Icc (b0VGamma n t) V0, R z = rb (t,z) ∧ P z = (1-eps)*φb (t,z)) ∧
        (∀ z ∈ Ico (b0VGamma n t) 0, G z =
          2*(n : ℝ)*|z|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n z)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X := H V0
        let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
        let XL := fun x => (R (F x),Real.log (derivWithin F (Icc t X) x*G (F x)),P (F x))
        let a := fun u => -((1-eps)*c)*Real.log (-u)
        ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
          (fun p => Real.exp (mixedDatum t a XL p).2.1)
          (fun p => (mixedDatum t a XL p).1)
          (fun p => (mixedDatum t a XL p).2.2),
        let K := fun p : ℝ × ℝ => (p.1,H p.2)
        let S := strip2 uIn t vE
        IsMaximalBackwardDevelopment d ∧
        H vE = v ∧
        firstStrip c Λ uIn eps ⊆ d.domain ∧
        IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) d.lapse d.radius d.scalar ∧
        S ⊆ K ⁻¹' d.domain ∧ S ⊆ E.domainEps ∧
        (∀ p ∈ S,
          E.OmegaEpsSq p = d.lapse (K p)*derivWithin H (Icc vE 0) p.2 ∧
          E.radiusEps p = d.radius (K p) ∧ E.phiEps p = d.scalar (K p)) ∧
        D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
        D.radius = (fun p => rb (toUV n p)) ∧ D.phi = (fun p => φb (toUV n p)) ∧
        E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
        let a0 := c^2
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
          Real.exp (-coneLogJacobian E a0 (fi p.2))
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        let F₁ := firstStrip c Λ uIn eps
        let DB := b0P n uIn V0
        ∀ u ∈ Icc uIn t, ∀ C4 : ℝ,
          |bondiGammabar F₁ d.radius (u,v) - bondiGammabar DB rb (u,vE)| ≤
            C4*eps*|u|^(2-eta) →
          |partialU F₁ d.scalar (u,v) - (1-eps)*partialU DB φb (u,vE)| ≤
            C4*eps*|u|^(1-a0*(a0+1)-eta) →
          (∀ x ∈ Icc vE 0,
            |partialU Dw φw (u,w x) - (1-eps)*partialU (b0P n uIn V0) φb (u,x)| ≤
              (C4+1)*eps*|u|^(1-a0*(a0+1)-eta) ∧
            |bondiGammabar Dw rw (u,w x) - bondiGammabar (b0P n uIn V0) rb (u,x)| ≤
              (C4+1)*eps*|u|^(2-eta)) ∧
          |partialU Dw φw (u,0) - (1-eps)*partialU (b0P n uIn V0) φb (u,0)| ≤
            (C4+1)*eps*|u|^(1-a0*(a0+1)-eta) ∧
          |bondiGammabar Dw rw (u,0) - bondiGammabar (b0P n uIn V0) rb (u,0)| ≤
            (C4+1)*eps*|u|^(2-eta) := by
  obtain ⟨UR,hUR,hUR1,eR,heR,heR16,CG,hCG,CZ,hCZ,HR⟩ :=
    rr654_prescribed_with_seam_geometry n hn Λ A hΛ hA
  obtain ⟨UB,hUB,_,eB,heB,_,C,hC,K,hK,HB⟩ :=
    bd_standing_background_slopes_and_width hn hΛ
  let B := max (max C CG) (CZ+1)
  let G := max (max C 1) (|Λ| * CG)
  have hCG0 : 0 < CG := one_pos.trans_le hCG
  have hCZ0 : 0 < CZ := one_pos.trans_le hCZ
  have hBBg : C ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBGe : CG ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBRe : CZ+1 ≤ B := le_max_right _ _
  have hGBg : C ≤ G := (le_max_left _ _).trans (le_max_left _ _)
  have hGGe : |Λ| * CG ≤ G := le_max_right _ _
  have hB : 1 ≤ B := hCG.trans hBGe
  have hG : 1 ≤ G := (le_max_right _ _).trans (le_max_left _ _)
  let MN := (2*(B^2*4)*(1+1)^(2*n))*(K + 2*K^n + 4*K^(2*n))
  let MG := (G*(1+1))*K
  let eN := BdSmall2.epsBarSup (1/(n:ℝ)) MN
  let eG' := BdSmall2.epsBarSup (1/(2*(n:ℝ))) MG
  have hMN : 1 ≤ MN := by
    have hSum : 1 ≤ K + 2*K^n + 4*K^(2*n) := by
      have hp : 0 ≤ 2*K^n + 4*K^(2*n) := by positivity
      linarith
    unfold MN
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (by norm_num)))
        (one_le_pow₀ (by norm_num))) hSum
  have hMG : 1 ≤ MG := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hG (by norm_num)) hK
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heN : 0 < eN := (BdSmall2.bdSmall_epsBarSup_bounds (by positivity) hMN).1
  have heG' : 0 < eG' := (BdSmall2.bdSmall_epsBarSup_bounds (by positivity) hMG).1
  let U := min (min UR UB) (1/(4*CZ))
  let e := min (min eR eB) (min eN eG')
  have hU : 0 < U := lt_min (lt_min hUR hUB) (by positivity)
  have he : 0 < e := lt_min (lt_min heR heB) (lt_min heN heG')
  have hUR' : U ≤ UR := (min_le_left _ _).trans (min_le_left _ _)
  have hUB' : U ≤ UB := (min_le_left _ _).trans (min_le_right _ _)
  have heR' : e ≤ eR := (min_le_left _ _).trans (min_le_left _ _)
  have heB' : e ≤ eB := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨U,hU,hUR'.trans hUR1,e,he,heR'.trans heR16,?_⟩
  intro uIn huIn V0 hV0 κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c t v V
  have huR : uIn ∈ Ioo (-UR) 0 := ⟨(neg_le_neg hUR').trans_lt huIn.1,huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg hUB').trans huIn.1.le,huIn.2⟩
  have heps := hε.1
  have he1 := hε.2.trans_le (min_le_right _ _)
  have hCut := hε.2.le.trans (min_le_left _ _)
  have he16 := hCut.trans (heR'.trans heR16)
  have huIn1 : -1 < uIn := (neg_le_neg (hUR'.trans hUR1)).trans_lt huIn.1
  have ht : uIn < t := ((bn01_between_iff huIn.2 huIn1 heps).mpr he1).1
  have ht0 : t < 0 := uEps_neg heps
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  obtain ⟨I,E,vStar,hvStar,O,Gin,R,P,hO,hRP,hGinput,d,hMax,hSeam,hFirst,hFirstSol,
    hMixed,hCover,hPhys,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hZ,_hOpen,hClosed,
    hRegP,hRegL,hRegR,hS1,hGrows⟩ :=
    HR uIn huR V0 hV0 κ Ωb rb φb
      ⟨hBg.1, strip2_finiteBackgroundPaperJets hn hΛ huIn.2 hV0.1 hBg.1 hBg.2, hBg.2⟩ hBgPos hCenter hCurve eps
      ⟨heps,lt_min (hε.2.trans_le ((min_le_left _ _).trans heR')) he1⟩
  refine ⟨I,E,vStar,hvStar,O,Gin,R,P,hO,hRP,hGinput,d,hMax,hSeam,hFirst,hFirstSol,
    hMixed,hCover,hPhys,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,?_⟩
  intro a T gamma w Ve fi Dw Ow rw pw F₁ Dbg u hu C4 hDataG hDataN
  have ha' : a = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  have hV : V < 0 := (rrP_actualVSeamUnit I E heps).1
  have hw : IsIncrDiffeoOn 4 w fi (Icc V 0) (Icc Ve 0) :=
    strip2G_actualChartC4 (a := a) E hV hV0.1.le
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  have hwV : Ve < 0 := by
    rw [← hw0]
    exact hw.strictMonoOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV
  have hWidthAndRows := HB uIn huB V0 hV0.1 hBg.1 hCenter eps heps
    (hCut.trans heB') he1
  have hBgRows := hWidthAndRows.2
  have hWidth := hWidthAndRows.1
  have hWidthE : |Ve| ≤ |V| := by
    change |tildeV eps a |t| (fun x => E.OmegaSq (t,x) /
      partialV E.domain E.radius (t,x)) V| ≤ |V|
    rw [hED,hEΩ,hER]
    exact hWidth.2.2.2
  have hE3 : IsDoubleNullSolution 3 Λ Dw Ow rw pw := by
    have hO3 : ContDiffOn ℝ 3 Ow Dw :=
      hRegL.exp.congr (fun p hp => (Real.exp_log (hClosed.2.2.2.2.2.1 p hp)).symm)
    exact ⟨by decide,hClosed.2.1,hO3,hRegR.of_le (by norm_num),hRegP,hClosed.2.2.2.2.2⟩
  have hERow (s : ℝ) (hs : s ∈ Icc uIn t) (y : ℝ) (hy : y ∈ Icc Ve 0) :
      (s,y) ∈ Dw ∧ (s,y) ∈ closure (interior Dw) := by
    have hShape : Dw = Icc uIn t ×ˢ Icc Ve 0 := by
      ext p
      exact ⟨fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩⟩
    rw [hShape,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo ht.ne,closure_Ioo hwV.ne]
    exact ⟨⟨hs,hy⟩,⟨hs,hy⟩⟩
  have hFirstMem (s : ℝ) (hs : s ∈ Icc uIn t) :
      (s,v) ∈ firstStrip c Λ uIn eps := strip2Z0_incomingInFirstStrip hΛ hcE heps hs
  have hSeamV : Ve ∈ Icc Ve 0 := ⟨le_rfl,hwV.le⟩
  have hInv : fi Ve = V := hw.leftInvOn ⟨le_rfl,hV.le⟩
  have hTraceR (s : ℝ) (hs : s ∈ Icc uIn t) : rw (s,Ve) = d.radius (s,v) := by
    change E.radiusEps (s,fi Ve) = d.radius (s,v)
    rw [hInv,(hPhys (s,V) ⟨hs.1,hs.2,le_rfl,hV.le⟩).2.1]
    change d.radius (s,bnc01CommonCoordinate n vStar V) = d.radius (s,v)
    rw [hSeam]
  have hTraceP (s : ℝ) (hs : s ∈ Icc uIn t) : pw (s,Ve) = d.scalar (s,v) := by
    change E.phiEps (s,fi Ve) = d.scalar (s,v)
    rw [hInv,(hPhys (s,V) ⟨hs.1,hs.2,le_rfl,hV.le⟩).2.2]
    change d.scalar (s,bnc01CommonCoordinate n vStar V) = d.scalar (s,v)
    rw [hSeam]
  have hDR := strip2G_horizontalTracePartialU (uniqueDiffOn_Icc ht) hu
    (fun s hs => (hERow s hs _ hSeamV).1) hFirstMem
    (hRegR.differentiableOn (by norm_num) _ (hERow u hu _ hSeamV).1)
    (hFirstSol.2.2.2.1.differentiableOn (by norm_num) _ (hFirstMem u hu)) hTraceR
  have hDP := strip2G_horizontalTracePartialU (uniqueDiffOn_Icc ht) hu
    (fun s hs => (hERow s hs _ hSeamV).1) hFirstMem
    (hRegP.differentiableOn (by norm_num) _ (hERow u hu _ hSeamV).1)
    (hFirstSol.2.2.2.2.1.differentiableOn (by norm_num) _ (hFirstMem u hu)) hTraceP
  have hDG : bondiGammabar Dw rw (u,Ve) =
      bondiGammabar (firstStrip c Λ uIn eps) d.radius (u,v) := by
    unfold bondiGammabar
    rw [hDR]
  change |bondiGammabar _ d.radius (u,v) - bondiGammabar Dbg rb (u,V)| ≤ _ at hDataG
  change |partialU _ d.scalar (u,v) - (1-eps)*partialU Dbg φb (u,V)| ≤ _ at hDataN
  rw [← hDG] at hDataG
  rw [← hDP] at hDataN
  have hu0 : u < 0 := hu.2.trans_lt ht0
  have huT : |t| ≤ |u| := by rw [abs_of_neg ht0,abs_of_neg hu0]; exact neg_le_neg hu.2
  have huSmall : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [huIn.1,hu.1]
  have hu1 : |u| ≤ 1 := huSmall.trans (hUR'.trans hUR1)
  have huAbs := abs_pos.mpr hu0.ne
  have ha0 : 0 ≤ a := sq_nonneg _
  have hUSmall : U ≤ 1/(4*CZ) := min_le_right _ _
  have heTail : e ≤ min eN eG' := min_le_right _ _
  have hBgSol := hBg.1
  have hCZSmall : CZ * |u|^(a+1) ≤ 1/4 := by
    have hp : |u|^(a+1) ≤ |u| := by
      conv_rhs => rw [← Real.rpow_one |u|]
      exact Real.rpow_le_rpow_of_exponent_ge huAbs hu1 (by linarith)
    calc
      _ ≤ CZ * |u| := mul_le_mul_of_nonneg_left hp hCZ0.le
      _ ≤ CZ*(1/(4*CZ)) := mul_le_mul_of_nonneg_left (huSmall.trans hUSmall) hCZ0.le
      _ = 1/4 := by field_simp
  have hRadiusRows x (hx : x ∈ Icc Ve 0) :
      |u|/4 ≤ rw (u,x) ∧ rw (u,x) ≤ |u| ∧ |partialU Dw rw (u,x)| ≤ B := by
    obtain ⟨hDist,hDeriv⟩ := hZ (u,x) (hERow u hu x hx).1
    change |rw (u,x) - |u|/2| ≤ CZ*|u|^(a+2) at hDist
    change |partialU Dw rw (u,x)+1/2| ≤ CZ*|u|^(a+1) at hDeriv
    have hErr : CZ * |u|^(a+2) ≤ |u|/4 := by
      rw [show a+2 = (a+1)+1 by ring, Real.rpow_add huAbs, Real.rpow_one, ← mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right hCZSmall huAbs.le]
    have hrange := abs_le.mp (hDist.trans hErr)
    have hru := abs_le.mp (hDeriv.trans hCZSmall)
    refine ⟨by linarith,by linarith,?_⟩
    exact (abs_le.mpr (show -(CZ+1) ≤ partialU Dw rw (u,x) ∧
      partialU Dw rw (u,x) ≤ CZ+1 from ⟨by linarith,by linarith⟩)).trans hBRe
  have hCompare x (hx : x ∈ Icc V 0) :
      |partialU Dw pw (u,w x) - (1-eps)*partialU Dbg φb (u,x)| ≤
        (C4+1)*eps*|u|^(1-a*(a+1)-eta) ∧
      |bondiGammabar Dw rw (u,w x) - bondiGammabar Dbg rb (u,x)| ≤
        (C4+1)*eps*|u|^(2-eta) := by
    have hwx := hw.mapsTo hx
    have hLeft y (hy : y ∈ Icc V x) : y ∈ Icc V 0 := ⟨hy.1,hy.2.trans hx.2⟩
    have hRight y (hy : y ∈ Icc Ve (w x)) : y ∈ Icc Ve 0 := ⟨hy.1,hy.2.trans hwx.2⟩
    have hRows y (hy : y ∈ Icc Ve (w x)) :=
      hGrows (u,y) (hERow u hu y (hRight y hy)).1
    rw [ha']
    apply bd_pair_from_slice_bounds hn hu0 hu1 huT hx hwx heps
      (he16.trans (by norm_num)) heta hK hB hG hBgSol hClosed
      (fun y hy => (hBgRows u hu y (hLeft y hy)).1)
      (fun y hy => hERow u hu y (hRight y hy))
      (fun y hy => (hRadiusRows y (hRight y hy)).1)
    · intro y hy
      exact ⟨(hRadiusRows y (hRight y hy)).2.2,
        (hS1 (u,y) (hERow u hu y (hRight y hy)).1).trans
          (mul_le_mul_of_nonneg_right hBGe (by positivity))⟩
    · intro y hy
      obtain ⟨hLower,hUpper,_,_,_,_,hPhi,_⟩ := hRows y hy
      have hvNonneg : 0 ≤ partialV Dw rw (u,y) := (by positivity : 0 ≤
        CG⁻¹*(|u|^(a+2)+|y|^(2*(n:ℝ)-1))).trans hLower
      have hPow : 2*(n:ℝ)-1 = ((2*n-1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
        push_cast
        rfl
      have hPowPhi : (n:ℝ)-1 = ((n-1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [abs_of_nonneg hvNonneg]
      constructor
      · rw [← ha']
        change partialV Dw rw (u,y) ≤ CG*(|u|^(a+2)+|y|^(2*(n:ℝ)-1)) at hUpper
        rw [hPow,Real.rpow_natCast] at hUpper
        exact hUpper.trans (mul_le_mul_of_nonneg_right hBGe (by positivity))
      rw [← ha']
      change |partialV Dw pw (u,y)| ≤ CG*(|u|^(a+1)+|y|^((n:ℝ)-1)*|u|^(-1/2:ℝ)) at hPhi
      rw [hPowPhi,Real.rpow_natCast] at hPhi
      exact hPhi.trans (mul_le_mul_of_nonneg_right hBGe (by positivity))
    · intro y hy
      rw [← ha']
      exact ((hBgRows u hu y (hLeft y hy)).2.2).trans
        (mul_le_mul_of_nonneg_right hBBg (by positivity))
    · intro y hy
      rw [← ha']
      exact ((hBgRows u hu y (hLeft y hy)).2.1).trans
        (mul_le_mul_of_nonneg_right hGBg (by positivity))
    · intro y hy
      rw [← ha']
      have hp := hERow u hu y (hRight y hy)
      have hOupper : |Ow (u,y)| ≤ CG * |u|^a := by
        rw [abs_of_pos (hE3.2.2.2.2.2.1 _ hp.1)]
        exact (hRows y hy).2.2.2.2.2.1
      have hr' := hRadiusRows y (hRight y hy)
      have hgbar := BdFam.gbar_slope_bound hE3 hp.1 hp.2 huAbs hCG0.le
        (by norm_num : (0:ℝ) ≤ 1) hOupper
        ⟨(by positivity : 0 ≤ |u|/4).trans hr'.1,by simpa only [one_mul] using hr'.2.1⟩
      exact (by simpa only [mul_one] using hgbar :
        |partialV Dw (bondiGammabar Dw rw) (u,y)| ≤ |Λ| * CG*|u|^(a+1)).trans
        (mul_le_mul_of_nonneg_right hGGe (by positivity))
    · simpa only [ha'] using hDataN
    · exact hDataG
    · exact hWidth.1
    · rw [← ha']
      exact hWidth.2.1
    · rw [← ha']
      exact hWidth.2.2.1
    · exact hWidthE
    · exact hCut.trans (heTail.trans (min_le_left _ _))
    · exact hCut.trans (heTail.trans (min_le_right _ _))
  have hAtZero := hCompare 0 ⟨hV.le,le_rfl⟩
  rw [hw0] at hAtZero
  exact ⟨hCompare,hAtZero.1,hAtZero.2⟩

end CriticalCollapse.Cond
