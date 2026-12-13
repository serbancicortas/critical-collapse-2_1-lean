module

public import CriticalCollapse.Proofs.Prio14.PrescribedC0
public import CriticalCollapse.Proofs.Prio14.SourceEndpointPairedClosedRecorded
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource

@[expose] public section

namespace CriticalCollapse.Prio14

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 MiscBGB NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

private theorem stripOutgoingCoordinate_eq_tildeV (t c eps : ℝ) (γ : ℝ → ℝ) :
    stripOutgoingCoordinate t c eps γ = tildeV eps (c^2) |t| γ := rfl

/-- Graph node S2-K20 (BDFAM-CLOSE §2.6). The two slopes are
paired by the same original outgoing label on the prescribed closed
developments. The sharper exponent 12, its 20 and 100 consequences,
and the radial-null exponent 8 all use one source-uniform coefficient. -/
theorem s2K20_on_prescribed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > (0 : ℝ), ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
      ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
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
        let Db := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
        ∃ Ob rb' φb' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ Db Ob rb' φb' ∧
          (∀ p ∈ b0D uIn,
            Ob (toUV n p) = (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)) * D.OmegaSq p ∧
            rb' (toUV n p) = D.radius p ∧ φb' (toUV n p) = D.phi p) ∧
          ∀ (u x : ℝ), u ∈ Icc uIn t → x ∈ Icc v 0 →
            let pe := (u, w (coordV n x))
            let pb := (u, coordV n x)
            (∀ q : MiscBGB.KFamily,
              |partialV Dw (q.value Dw Ωw rw φw) pe| +
                |partialV Db (q.value Db Ob rb' φb') pb| ≤ C * |u| ^ (-12 : ℝ) ∧
              |partialV Dw (q.value Dw Ωw rw φw) pe| +
                |partialV Db (q.value Db Ob rb' φb') pb| ≤ C * |u| ^ (-20 : ℝ) ∧
              |partialV Dw (q.value Dw Ωw rw φw) pe| +
                |partialV Db (q.value Db Ob rb' φb') pb| ≤ C * |u| ^ (-100 : ℝ)) ∧
            |partialV Dw (MiscBGB.KFamily.value .radialNull Dw Ωw rw φw) pe| +
              |partialV Db (MiscBGB.KFamily.value .radialNull Db Ob rb' φb') pb| ≤
              C * |u| ^ (-8 : ℝ) := by
  classical
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,sourceTrace⟩ :=
    Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,sourceGap⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UE,hUE,hUE1,e,he,he16,CG,hCG,run⟩ :=
    s2C0_on_prescribed_background_of_curve_data n hn Λ A hΛ hA
  obtain ⟨UB,hUB,assemble⟩ := s2_endpoint_and_paired_slopes_of_closed_recorded_inputs hn hΛ
  let U := min UE (min UI (min UG UB))
  have hU : 0 < U := lt_min hUE (lt_min hUI (lt_min hUG hUB))
  let Data := ℝ × ℝ × ℝ × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  let J := {j : Data // let (uIn, V0, eps, Ωb, rb, φb) := j
    uIn ∈ Ioo (-U) 0 ∧ V0 ∈ Ioc (0:ℝ) 1 ∧ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) ∧
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rb (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u)=0 ∧
        φb (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rb (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) ∧
    (∀ p ∈ regionExt uIn V0,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2))}
  let uIn (j : J) := j.1.1
  let V0 (j : J) := j.1.2.1
  let eps (j : J) := j.1.2.2.1
  let Ωb (j : J) := j.1.2.2.2.1
  let rb (j : J) := j.1.2.2.2.2.1
  let φb (j : J) := j.1.2.2.2.2.2
  have hu (j : J) := j.2.1
  have hV0 (j : J) := j.2.2.1
  have heps (j : J) := j.2.2.2.1
  have hBg (j : J) := j.2.2.2.2.1
  have hExt (j : J) := j.2.2.2.2.2
  have hAbs (j : J) : |uIn j| ≤ U := by rw [abs_of_neg (hu j).2]; exact neg_le.mp (hu j).1.le
  have hPaper (j : J) := (NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ (hu j).2 (hV0 j).1 (hBg j)).1
  have hCentre (j : J) := (NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ (hu j).2 (hV0 j).1 (hBg j)).2
  have hCurve (j : J) : HasCurveCData (b0c n) Λ (uIn j) (regionI (b0c n) Λ (uIn j))
      A (paperLapse n (Ωb j)) (fun p => rb j (toUV n p)) (fun p => φb j (toUV n p)) := by
    have huI : uIn j ∈ Ico (-UI) 0 :=
      ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans (hu j).1.le,(hu j).2⟩
    have hGap := sourceGap (uIn j)
      ((hAbs j).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ (hu j).2 hGap
    have hRI := B0in286.b0RegionI_eq_regionI hn Λ (uIn j)
    have hSub : regionI (b0c n) Λ (uIn j) ⊆ b0D (uIn j) := by
      rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ (hu j).2 hGap)]
      exact subset_union_left
    have hDiff : UniqueDiffOn ℝ (regionI (b0c n) Λ (uIn j)) := hRI ▸ hRegI.unique
    have hTwo := hPaper j 2 le_rfl
    exact sourceTrace (uIn j) huI _ _ _ (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
      (RiiOwnerB.centerData_restrict hTwo hDiff hSub (hCentre j))
  have hRun (j : J) := run (uIn j)
    (show uIn j ∈ Ioo (-UE) 0 from
      ⟨(neg_le_neg (min_le_left _ _)).trans_lt (hu j).1,(hu j).2⟩)
    (V0 j) (hV0 j) (kappaLN n (b0c n) Λ) (Ωb j) (rb j) (φb j)
    (hBg j) (hExt j) (hCentre j) (hCurve j) (eps j) (heps j)
  choose D E vStar hvStar O G R P hO hTrace hG d hMax hSeam hFirst hFirstSol hSecond
    hSecondE hFields hDD hDO hDR hDP hED hEO hER hEphi hC0 hOpenSol hSol hPhi hLog hR hS1 hRows
    using hRun
  let c := b0c n
  have ha : c^2 = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  let t (j : J) := uEps (eps j)
  let V (j : J) := epsilonVSeam n c Λ (eps j)
  let γ (j : J) x := (E j).OmegaSq (t j,x)/partialV (E j).domain (E j).radius (t j,x)
  let w (j : J) := tildeV (eps j) (c^2) |t j| (γ j)
  let fi (j : J) := Function.invFunOn (w j) (Icc (V j) 0)
  let S (j : J) := Icc (uIn j) (t j) ×ˢ Icc (w j (V j)) 0
  let Ω (j : J) (p : ℝ × ℝ) := (E j).OmegaEpsSq (p.1,fi j p.2) *
    Real.exp (-coneLogJacobian (E j) (c^2) (fi j p.2))
  let r (j : J) (p : ℝ × ℝ) := (E j).radiusEps (p.1,fi j p.2)
  let φ (j : J) (p : ℝ × ℝ) := (E j).phiEps (p.1,fi j p.2)
  have hS (j : J) : strip2 (uIn j) (t j) (w j (V j)) = S j := strip2_eq_prod _ _ _
  have hinv (x : ℝ) (hx : x < 0) : b0Vchart n (-|x|^(2*n)) = x :=
    SmallB151.coordV_negPow (by omega : 1 ≤ n) hx.le
  have hRTrace (j : J) (x : ℝ) (_ : x ∈ Icc (V j) 0) (hx : x < 0) :
      (E j).radius (t j,x) = (D j).radius (Eiib299.chartW n (t j,x)) := by
    rw [hER j,hDR j]
    change rb j (t j,x) = rb j (t j,b0Vchart n (-|x|^(2*n)))
    rw [hinv x hx]
  have hOTrace (j : J) (x : ℝ) (_ : x ∈ Icc (V j) 0) (hx : x < 0) :
      (E j).OmegaSq (t j,x) = (2*(n:ℝ)*|x|^(2*(n:ℝ)-1)) *
        (D j).OmegaSq (Eiib299.chartW n (t j,x)) := by
    rw [hEO j,hDO j]
    change Ωb j (t j,x) = (2*(n:ℝ)*|x|^(2*(n:ℝ)-1)) *
      (Ωb j (t j,b0Vchart n (-|x|^(2*n)))/(2*(n:ℝ)*|b0Vchart n (-|x|^(2*n))|^(2*(n:ℝ)-1)))
    rw [hinv x hx]
    have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hJ : 2*(n:ℝ)*|x|^(2*(n:ℝ)-1) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hN) (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _)).ne'
    rw [mul_comm (2*(n:ℝ)*|x|^(2*(n:ℝ)-1)),div_mul_cancel₀ _ hJ]
  have heAdm (j : J) : eps j < eps1 (uIn j) := (heps j).2.trans_le (min_le_right _ _)
  have hCut (j : J) : uIn j ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (hu j).1.le,(hu j).2⟩
  have hCG0 := one_pos.trans_le hCG
  have hc1 : (1:ℕ) ≤ n := by omega
  have hc2 : (2:ℕ) ≤ n := by omega
  have hc3 : (3:ℕ) ≤ n := by omega
  obtain ⟨UP,C,EP,hUP,hC,hEP,paired⟩ :=
    assemble J c eps uIn V0 D E ha
      (fun j => ⟨(heps j).1, ((heps j).2.trans_le (min_le_left _ _)).le.trans he16⟩)
      heAdm hCut (fun j => (hV0 j).1.le)
      (fun j => by rw [hDO j,hDR j,hDP j]; exact hPaper j 2 le_rfl)
      (fun j => by rw [hDO j,hDR j,hDP j]; exact hCentre j)
      hRTrace hOTrace Ω r φ
      (fun j => by
        change IsDoubleNullSolution 2 Λ (S j) (Ω j) (r j) (φ j)
        rw [← hS]
        exact hSol j)
      ⟨U,4,1,2,CG,e,hU,by norm_num,one_pos,by norm_num,hCG0,he,
        fun j _ _ p hp => by
          have hp' : p ∈ strip2 (uIn j) (t j) (w j (V j)) := by
            rw [hS]
            exact hp
          simpa only [strip2_eq_prod,stripOutgoingCoordinate,tildeV,S,Ω,r,φ,fi,w,γ,V,t,c,
            ← Real.rpow_natCast, Nat.cast_sub hc1, Nat.cast_one, ← ha] using hC0 j p hp' ⟩
      ⟨U,CG,e,hU,hCG0,he,fun j _ _ _ _ => by
        refine ⟨?_,?_,?_,fun p hp => ?_⟩
        · change ContDiffOn ℝ 3 (φ j) (S j)
          rw [← hS]
          exact hPhi j
        · change ContDiffOn ℝ 3 (fun p => Real.log (Ω j p)) (S j)
          rw [← hS]
          exact hLog j
        · change ContDiffOn ℝ 4 (r j) (S j)
          rw [← hS]
          exact hR j
        · have hp' : p ∈ strip2 (uIn j) (t j) (w j (V j)) := by
            rw [hS]
            exact hp
          obtain ⟨rlo,rhi,glo,ghi,olo,ohi,pv,lv,rvv,pvv,lvv,rvvv,pvvv⟩ := hRows j p hp'
          have h := And.intro rlo (And.intro rhi (And.intro glo (And.intro ghi
            (And.intro olo (And.intro ohi (And.intro pv (And.intro lv (And.intro rvv
            (And.intro pvv (And.intro lvv (And.intro rvvv (And.intro pvvv (hS1 j p hp')))))))))))))
          simpa only [← Real.rpow_natCast, Nat.cast_sub hc1, Nat.cast_sub hc2, Nat.cast_sub hc3,
            Nat.cast_one, Nat.cast_ofNat, ← ha, bondiGamma, strip2_eq_prod,
            stripOutgoingCoordinate_eq_tildeV,S,Ω,r,φ,fi,w,γ,V,t,c] using! h⟩
  let B := min U UP / 2
  let eB := min e EP / 2
  have hB : 0 < min U UP := lt_min hU hUP
  have heB : 0 < min e EP := lt_min he hEP
  refine ⟨B,half_pos hB,((half_lt_self hB).le.trans (min_le_left _ _)).trans
    ((min_le_left _ _).trans hUE1), eB,half_pos heB,
    ((half_lt_self heB).le.trans (min_le_left _ _)).trans he16,C,hC,?_⟩
  intro u huB V₀ hV₀ Ob rb₀ φb₀ bg ext ε hε hεB hε1 c' t' v' V'
  have hSmallU : B < U := (half_lt_self hB).trans_le (min_le_left _ _)
  have hSmallE : eB < e := (half_lt_self heB).trans_le (min_le_left _ _)
  let j : J := ⟨(u,V₀,ε,Ob,rb₀,φb₀),
    ⟨(neg_lt_neg hSmallU).trans_le huB.1,huB.2⟩,hV₀,
    ⟨hε,lt_min (hεB.trans_lt hSmallE) hε1⟩,bg,ext⟩
  have hjU : |uIn j| ≤ UP := by
    change |u| ≤ UP
    rw [abs_of_neg huB.2]
    exact (neg_le.mp huB.1).trans ((half_lt_self hB).le.trans (min_le_right _ _))
  have hjE : eps j ≤ EP := hεB.trans ((half_lt_self heB).le.trans (min_le_right _ _))
  obtain ⟨_,_,_,O',r',φ',hSol',_,_,_,hChart',hSlope⟩ := paired j hjU hjE
  refine ⟨D j,E j,vStar j,hvStar j,O j,G j,R j,P j,hO j,hTrace j,hG j,d j,hMax j,hSeam j,
    hFirst j,hFirstSol j,hSecond j,hSecondE j,hFields j,hDD j,hDO j,hDR j,hDP j,
    hED j,hEO j,hER j,hEphi j,O',r',φ',hSol',hChart' (b0Par_c_pos n hn),?_⟩
  intro x y hx hy
  simpa only [strip2_eq_prod,stripOutgoingCoordinate,tildeV,S,Ω,r,φ,fi,w,γ,V,t,c,
    j,uIn,V0,eps] using hSlope x y hx hy

end CriticalCollapse.Prio14
