module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedStrongGeometry
public import CriticalCollapse.Proofs.RrChainC.FirstStripScalarTransport
public import CriticalCollapse.Proofs.RrChainC.FirstStripGarfMatchingTrace
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 Riixi300 B0 B0x287 Rrx294 Prio12

/-- RR-64-B1 and STRIP2-B, STRIP2-CLOSE §§2.2–2.7. The prescribed
mixed solution supplies on its closed first strip the radius and
scalar incoming rows and the improved relative gamma bound consumed
on the incoming edge of the second strip. -/
theorem rr64b1_prescribedIncomingRows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cr > 0, ∃ Cu > 0, ∃ Cφ > 0,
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
      let β := 2-alphaC d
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
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      P₀ ⊆ D ∧ IsDoubleNullSolution 3 Λ S Ω r φ ∧
      ∀ p ∈ S,
        |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧
        |partialU S r p+1/2| ≤ Cu*|p.1|^2 ∧
        abs (partialU S φ p-d/|p.1|) ≤ Cφ*|p.1|^(1-alphaC d) ∧
        |(Ω p/partialV S r p)/gammaA d Λ p-1| ≤ Cγ*|p.1|^β := by
  have hc := b0c_sq_eq n hn
  obtain ⟨US,hUS,eS,heS,heS16,Cγ,hCγ,_,_,Cr,hCr,Cu,hCu,HS⟩ :=
    rr64b1_prescribedStrongGeometry hn hΛ
  obtain ⟨UA,hUA,eA,heA,B,hB,HA⟩ := rr64b1_prescribedApproximateGradient hn hΛ
  obtain ⟨UC,hUC,eC,heC,LC,hLC,HC⟩ := rr64A_curveScalarDerivativesOfStandingBackground hn hΛ
  obtain ⟨L,hL,HL⟩ := rr64b1_garfMatchingIncoming hn hΛ
  obtain ⟨Cφ,hCφ,HT⟩ := rr64b1_scalarFromSliceEnergy hn hΛ hB.le hCr.le
    (add_pos hLC hL).le (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨UP,hUP,HP⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨UB,hUB,HB⟩ := firstStrip_continuationBoundary hΛ
  let Ub := min 1 (min (1/(4*Cr)) (1/(2*Cu)))
  let U := min (min US UA) (min UC (min (min UP UB) Ub))
  let e := min eS (min eA eC)
  have hUb : 0 < Ub := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨U,lt_min (lt_min hUS hUA) (lt_min hUC (lt_min (lt_min hUP hUB) hUb)),
    e,lt_min heS (lt_min heA heC),(min_le_left _ _).trans heS16,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he X η c t d a β S P I vCap P₀
    hIn hCap a₀ XL Ωm rm φm hMix dev hMax D Ω r φ hI hID hCI hData
  have huCut (L : ℝ) (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans hu.1,hu.2⟩
  have heCut (L : ℝ) (hL : e ≤ L) : eps ∈ Ioo (0:ℝ) (min L (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hL le_rfl)⟩
  have hUS' : U ≤ US := (min_le_left _ _).trans (min_le_left _ _)
  have hUA' : U ≤ UA := (min_le_left _ _).trans (min_le_right _ _)
  have hUC' : U ≤ UC := (min_le_right _ _).trans (min_le_left _ _)
  have hUgeo : U ≤ min (min UP UB) Ub := (min_le_right _ _).trans (min_le_right _ _)
  have hUP' : U ≤ UP := hUgeo.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUB' : U ≤ UB := hUgeo.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hUb' : U ≤ Ub := hUgeo.trans (min_le_right _ _)
  have heS' : e ≤ eS := min_le_left _ _
  have heA' : e ≤ eA := (min_le_right _ _).trans (min_le_left _ _)
  have heC' : e ≤ eC := (min_le_right _ _).trans (min_le_right _ _)
  have he16 : eps ∈ Ioc (0 : ℝ) (1/16) :=
    ⟨he.1,((he.2.trans_le ((min_le_left _ _).trans heS')).le).trans heS16⟩
  have hu1 := huCut 1 (hUb'.trans (min_le_left _ _))
  have hpar := RrChainA.rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hpar.1 hpar.2 he.1.le he16.2
  have ha : (3/4 : ℝ) ≤ a := hshift.2.2.2.1.le
  have ha1 : a < 1 := hshift.2.2.2.2.1.trans_lt hpar.2
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  obtain ⟨hCover,hRows⟩ := HS uIn (huCut US hUS') V0 hV0 Ωb rb φb hSb hCb eps (heCut eS heS')
    X η hIn hCap a₀ XL Ωm rm φm hMix dev hMax hI hID hCI hData
  obtain ⟨hUnion,hMeet,_,_,_,_⟩ := HP c eps he.1 ha uIn (huCut UP hUP') X hCap
  change I ∪ S = P₀ at hUnion
  change I ∩ S = curveEps uIn t c Λ eps at hMeet
  have hSD : S ⊆ D := (show S ⊆ P₀ from hUnion ▸ subset_union_right).trans hCover
  have hS := RrChainD.rr64b1_restrictAmbientFirstStrip hΛ he.1 hd hIn dev.solution hSD
  have hSolI := Model2.isDoubleNullSolution_mono dev.solution hID hI
  have hRegR := dev.solution.2.2.2.1.differentiableOn (by norm_num)
  have hRegP := dev.solution.2.2.2.2.1.differentiableOn (by norm_num)
  have hU (p) (hp : p ∈ S) : partialU S r p = partialU D r p :=
    Model2.partialU_subset hSD hS.2.1 hp (hRegR p (hSD hp))
  have hV (p) (hp : p ∈ S) : partialV S r p = partialV D r p :=
    Model2.partialV_subset hSD hS.2.1 hp (hRegR p (hSD hp))
  have hCurve := HC uIn (huCut UC hUC') V0 hV0 Ωb rb φb hSb hCb eps (heCut eC heC')
    Ω r φ hSolI hCI hData
  have hTrace (u : ℝ) (hu : u ∈ Icc uIn t) :
      abs (partialU S φ (u,vCurveEps c Λ eps u)-d/|u|) ≤ (LC+L)*|u|^(1-alphaC d) := by
    let z := (u,vCurveEps c Λ eps u)
    have hz : z ∈ I ∩ S := hMeet ▸ (show z ∈ curveEps uIn t c Λ eps from ⟨hu.1,hu.2,rfl⟩)
    have hEq : partialU S φ z = partialU I φ z :=
      (Model2.partialU_subset hSD hS.2.1 hz.2 (hRegP z (hSD hz.2))).trans
        (Model2.partialU_subset hID hI hz.1 (hRegP z (hID hz.1))).symm
    have hu0 : u ∈ Ico (-1:ℝ) 0 := ⟨hu1.1.trans hu.1,hu.2.trans_lt (uEps_neg he.1)⟩
    have hlead := HL hc he16 hu0
    have hbase := (hCurve u hu).1
    have hh : |u|^(1-alphaC d+(a+1)/2) ≤ |u|^(1-alphaC d) := by
      have huabs : |u| ≤ 1 := by rw [abs_of_neg hu0.2]; linarith only [hu0.1]
      apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.2.ne) huabs
      have : 0 ≤ a := sq_nonneg d
      linarith
    change abs (partialU S φ z-d/|u|) ≤ _
    rw [hEq]
    exact (abs_sub_le _ (GarfExact.phiU d z) _).trans
      ((add_le_add (hbase.trans (mul_le_mul_of_nonneg_left hh hLC.le)) hlead).trans_eq (by ring))
  have hRadius (p : ℝ × ℝ) (hp : p ∈ S) :
      |p.1|/4 ≤ r p ∧ r p ≤ |p.1| ∧ |r p-|p.1|/2| ≤ Cr*|p.1|^(d^2+2) ∧
      |partialU S r p+1/2| ≤ 1/2 := by
    have hneg := hp.1.2.1.trans_lt (uEps_neg he.1)
    have hx : 0 < |p.1| := abs_pos.mpr hneg.ne
    have hxU : |p.1| ≤ Ub := by
      rw [abs_of_neg hneg]
      exact (neg_le.mp (hu.1.trans hp.1.1)).trans hUb'
    have hx1 := hxU.trans (min_le_left _ _)
    have hxCr := hxU.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hxCu := hxU.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCrX : Cr*|p.1| ≤ 1/4 := by
      have hh := (le_div_iff₀ (show 0 < 4*Cr by positivity)).mp hxCr
      nlinarith only [hh]
    have hCuX : Cu*|p.1| ≤ 1/2 := by
      have hh := (le_div_iff₀ (show 0 < 2*Cu by positivity)).mp hxCu
      nlinarith only [hh]
    have hpow : |p.1|^(a+2) ≤ |p.1|^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [ha])
    have hr := (hRows p hp).2.2.2.2.1
    have hr' := (abs_le.mp (hr.trans (mul_le_mul_of_nonneg_left hpow hCr.le)))
    have h4 : Cr*|p.1|^2 ≤ |p.1|/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hCrX hx.le]
    have hu' := (hRows p hp).2.2.2.2.2
    rw [← hU p hp] at hu'
    have hsq : |p.1|^2 ≤ |p.1| := by nlinarith only [mul_le_mul_of_nonneg_right hx1 hx.le]
    exact ⟨by linarith only [hr'.1,h4],by linarith only [hr'.2,h4,hx.le],hr,
      hu'.trans ((mul_le_mul_of_nonneg_left hsq hCu.le).trans hCuX)⟩
  let b := 1-a
  let m := 1/(2*b)
  let K := (curveCoeffEps c Λ eps)^b
  let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
  let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
  let E := F '' S
  let Vc := fun u : ℝ => -(K*|u|^β)
  let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
    partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
  let φC := fun u => φ (u,vCurve d Λ u)
  let Φ := phiA d Λ θ φC ∘ w
  have hNeg (q) (hq : q ∈ S) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he.1))
  have hE : UniqueDiffOn ℝ E :=
    (negativePowerChart_nullReparam (sub_pos.mpr ha1) hNeg 2).uniqueDiffOn_image (by norm_num) hS.2.1
  obtain ⟨hΦ,hGrad⟩ := HA uIn (huCut UA hUA') V0 hV0 Ωb rb φb hSb hCb eps
    (heCut eA heA') hIn hI hID dev.solution hCI hData E (by rfl) hE
  have hFlux (q : ℝ × ℝ) (hq : q ∈ E) :
      (∫ W in Vc q.1..q.2, (partialV E ((φ ∘ w)-Φ) (q.1,W))^2) ≤
      (1/2)*|q.1|^(RiiEps.energyOne m) := by
    obtain ⟨p,hp,rfl⟩ := hq
    have h := (hRows p hp).1
    rw [inter_eq_left.mpr hSD] at h
    apply le_trans _ h
    exact le_add_of_nonneg_right (integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _))
  have hScalar := HT hc hu1 he16 hIn Ω r φ Φ (LocRi191.gtContU_solution_two hS)
    (hΦ.of_le (by norm_num)) hRadius hTrace (fun p hp => by
      have h := (hGrad p hp).2
      exact h.trans_eq (by ring)) hFlux
  refine ⟨hCover,hS,fun p hp => ?_⟩
  have hh := hRows p hp
  exact ⟨hh.2.2.2.2.1,hU p hp ▸ hh.2.2.2.2.2,hScalar p hp,hV p hp ▸ hh.2.2.1⟩

end CriticalCollapse.RrChainC
