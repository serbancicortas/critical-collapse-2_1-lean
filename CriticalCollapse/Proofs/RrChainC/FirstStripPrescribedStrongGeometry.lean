module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedMixedSweep

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 Riixi300 B0 B0x287 Rrx294 Prio12

/-- RR-64-B1, L.1542–1640. Recover the two energy bounds and the full
relative gamma and outgoing-radius improvements, with the pointwise
radius and incoming radius-slope estimates on the covered first
strip of the prescribed mixed development. -/
theorem rr64b1_prescribedStrongGeometry {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), ∀ X η : ℝ,
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let P := kM uIn t X
      let I := regionIEps uIn t c Λ eps
      let vCap := vCurveEps c Λ eps t
      let P₀ := kM uIn t vCap
      uIn < t → vCap ≤ X →
      ∀ (a₀ : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm →
      ∀ dev : BackwardDevelopment 3 Λ P (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
      IsMaximalBackwardDevelopment dev →
      let D := dev.domain
      let Ω := dev.lapse
      let r := dev.radius
      let φ := dev.scalar
      let B := S ∩ D
      let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
      let T := F '' B
      let VC := fun x : ℝ => -(K*|x|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
        partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
      let φC := fun u => φ (u,vCurve d Λ u)
      let Φ := phiA d Λ θ φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU T ψ
      let g := partialV T ψ
      let γ := Model2.renormLapse D Ω r
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      P₀ ⊆ D ∧ ∀ p ∈ S,
        ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
          (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
          (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
        ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
          (1/2)*|p.1|^(RiiEps.energyTwo m)) ∧
        |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
        (∃ e, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2 := by
  have hnR : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := rr64b1_prescribedMixedSweep hn hΛ
  obtain ⟨UG,hUG,eG,heG,Cγ,hCγ,Cd,hCd,HG⟩ := rr64b1_prescribedPastGeometry hn hΛ
  obtain ⟨UZ,hUZ,eZ,heZ,_,HZ⟩ := rr64b1_geometricSublevelTransfer n (b0c n) Λ hn hc hΛ
  obtain ⟨UM,hUM,eM,heM,A,hA,HM⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨UP,hUP,HP⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  obtain ⟨UB,hUB,HB⟩ := firstStrip_continuationBoundary hΛ
  obtain ⟨UR,hUR,Cr,hCr,_,_,Cu,hCu,HR⟩ := rr64b1_testPastGeometry n (b0c n) Λ A hn hc hΛ hA
  let U := min (min US UG) (min (min UZ UM) (min UP (min UB UR)))
  let e := min (min eS eG) (min (min eZ eM) eW)
  refine ⟨U,lt_min (lt_min hUS hUG) (lt_min (lt_min hUZ hUM) (lt_min hUP (lt_min hUB hUR))),
    e,lt_min (lt_min heS heG) (lt_min (lt_min heZ heM) heW),
    (min_le_left _ _).trans ((min_le_left _ _).trans heS16),Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he X η c t d a b m β K S P I vCap P₀ hIn hCap
    a₀ XL Ωm rm φm hMix dev hMax D Ω r φ B F T VC uC Q w θ φC Φ ψ f g γ hI hID hCI hData
  have huCut (L : ℝ) (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans hu.1,hu.2⟩
  have heCut (L : ℝ) (hL : e ≤ L) : eps ∈ Ioo (0:ℝ) (min L (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hL le_rfl)⟩
  have heL (L : ℝ) (hL : e ≤ L) : eps ∈ Ioo (0:ℝ) L :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans hL)⟩
  have hUS' : U ≤ US := (min_le_left _ _).trans (min_le_left _ _)
  have hUG' : U ≤ UG := (min_le_left _ _).trans (min_le_right _ _)
  have hUZ' : U ≤ UZ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUM' : U ≤ UM := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hUP' : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUB' : U ≤ UB := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUR' : U ≤ UR := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heS' : e ≤ eS := (min_le_left _ _).trans (min_le_left _ _)
  have heG' : e ≤ eG := (min_le_left _ _).trans (min_le_right _ _)
  have heZ' : e ≤ eZ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have heM' : e ≤ eM := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have heW' : e ≤ eW := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hP₀,hBounds,_,_,_⟩ := HS uIn (huCut US hUS') V0 hV0 Ωb rb φb hSb hCb
    eps (heCut eS heS') X η hIn hCap a₀ XL Ωm rm φm hMix dev hMax hI hID hCI hData
  obtain ⟨ha,ha₁,_,_,_⟩ := HW c hc' eps ⟨he.1.le,(heL eW heW').2.le⟩
  have hb : 0 < b := sub_pos.mpr ha₁
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  obtain ⟨hUnion,hMeet,_,_,_,hPast⟩ := HP c eps he.1 ha uIn (huCut UP hUP') X hCap
  change I ∪ S = P₀ at hUnion
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  have hS₀ : S ⊆ P₀ := hUnion ▸ subset_union_right
  have hSP : S ⊆ P := hS₀.trans (fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hCap⟩)
  have hCurve := HM uIn (huCut UM hUM') V0 hV0 Ωb rb φb hSb hCb
    eps (heCut eM heM') hI hID dev.solution hCI hData
  have hvAbove := (HB c eps he.1 ha uIn (huCut UB hUB') hIn).2
  have hCurveD (u : ℝ) (hu : u ∈ Icc uIn t) :
      (u,vCurve d Λ u) ∈ D ∧ 0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u) := by
    have hz : (u,vCurve d Λ u) ∈ curveEps uIn t c Λ eps :=
      ⟨hu.1,hu.2,(congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u).symm⟩
    have hz' : (u,vCurve d Λ u) ∈ I ∩ S := by rwa [hMeet]
    have hq := hvAbove _ hz'.2
    exact ⟨hID hz'.1,dev.positive _ (hID hz'.1) (fun h => (ne_of_lt hq) h),
      (by norm_num : (0:ℝ) < 1/4).trans_le (hCurve u hu).2.1⟩
  have hSol := LocRi191.gtContU_solution_two dev.solution
  obtain ⟨_,hT,_,_,_⟩ := firstStrip_coveredScalarRegularity hΛ he.1 hIn ha ha₁ hSol
    dev.relativeOpen hSP hCurveD
  have hNeg (q : ℝ × ℝ) (hq : q ∈ B) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hd q hq.1
  have hwT : w '' T = B := by
    change w '' (F '' B) = B
    rw [image_image]
    have hInv : EqOn (w ∘ F) id B := by
      intro p hp
      simp only [F,w,Function.comp_apply,id_eq,negativePowerChart_inverse hb.ne' (hNeg p hp),Prod.eta]
    change (w ∘ F) '' B = B
    rw [hInv.image_eq,image_id]
  have hB : UniqueDiffOn ℝ B := by
    rw [← hwT]
    apply (negativePowerChart_nullReparam (inv_pos.mpr hb) _ 2).uniqueDiffOn_image (by norm_num) hT
    rintro _ ⟨p,hp,rfl⟩
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp)) _)
  have hZ := HZ eps (heL eZ heZ') uIn (huCut UZ hUZ')
  have hWeakGeom (p) (hp : p ∈ S ∩ P₀) :
      |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
      |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) := by
    have h₃ := (hBounds 2 p hp.1).trans (by norm_num : (1/2 : ℝ) ≤ 1)
    have h₄ := (hBounds 3 p hp.1).trans (by norm_num : (1/2 : ℝ) ≤ 1)
    change |p.1|^(-β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)*
      |Ω p/max (partialV D r p) (1/8)-gammaA d Λ p| ≤ 1 at h₃
    change |p.1|^(-β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))⁻¹*
      |partialV D r p-dvRA d Λ p| ≤ 1 at h₄
    obtain ⟨_,hγ,hr,_⟩ := hZ p hp.1 (Ω p) (partialV D r p) (by simpa only [inv_inv] using h₃) h₄
    exact ⟨hγ,hr⟩
  have hEnergy (p : ℝ × ℝ) (hp : p ∈ S) :
      ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
        (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
        (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
      ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
        (1/2)*|p.1|^(RiiEps.energyTwo m)) := by
    have hx := abs_pos.mpr (hp.1.2.1.trans_lt (uEps_neg he.1)).ne
    exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp (hBounds 0 p hp),
      (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp (hBounds 1 p hp)⟩
  have hWeakEnergy (z : ℝ × ℝ) (hz : z ∈ F '' (S ∩ P₀)) :
      (∫ W in VC z.1..z.2, (g (z.1,W))^2) +
        (∫ p in Q z, |p.1|⁻¹*(g p)^2 ∂(volume.prod volume)) ≤ |z.1|^(RiiEps.energyOne m) ∧
      (∫ x in z.1..uC z.2, |x|^a*(f (x,z.2))^2) ≤ |z.1|^(RiiEps.energyTwo m) := by
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨h₁,h₂⟩ := hEnergy p hp.1
    exact ⟨h₁.trans (mul_le_of_le_one_left (by positivity) (by norm_num)),
      h₂.trans (mul_le_of_le_one_left (by positivity) (by norm_num))⟩
  have hStrong := HG uIn (huCut UG hUG') V0 hV0 Ωb rb φb hSb hCb eps (heCut eG heG') X
    D P₀ Ω r φ hIn (hUnion ▸ hPast) hSP hP₀ dev.solution hB hI hID hCI hData hWeakGeom hWeakEnergy
  have hPast₀ : IsBPast P P₀ := hUnion ▸ hPast
  have he16 : eps ∈ Ioc (0 : ℝ) (1/16) := ⟨he.1,(heL eS heS').2.le.trans heS16⟩
  have hRadius := HR eps he16 uIn (huCut UR hUR') X D P₀ Ω r φ hPast₀ hSP hP₀ hSol
    (fun u hu => ⟨(hCurve u hu).2.2.1,(hCurve u hu).2.2.2.1⟩) hWeakGeom
  refine ⟨hP₀,fun p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := hEnergy p hp
  have hh := hStrong p ⟨hp,hS₀ hp⟩
  have hR := hRadius p ⟨hp,hS₀ hp⟩
  exact ⟨h₁,h₂,hh.1,hh.2.2.2.1,hR.1.2.1,hR.2.2.2.1⟩

end CriticalCollapse.RrChainC
