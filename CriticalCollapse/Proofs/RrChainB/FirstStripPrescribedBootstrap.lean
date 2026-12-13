module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPrescribedSeed
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedStrongGeometry
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC

/-- Graph node RR-64-B1 (RR-64-B §3.2–3.4): the actual prescribed
development reaches the first-strip cap, with the two energy bounds
and the strong gamma and outgoing-radius errors in the power chart. -/
theorem rr64B1_prescribedExistenceAndBootstrap {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := vCurveEps c Λ eps t
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
        ∃ dev : BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧
        let D := dev.domain
        let Ω := dev.lapse
        let r := dev.radius
        let φ := dev.scalar
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        let T := F '' S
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
        UniqueDiffOn ℝ I ∧ I ⊆ D ∧
        HasCenterData I a₀ Ω r φ ∧
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
        P₀ ⊆ D ∧ S ⊆ D ∧ IsDoubleNullSolution 3 Λ S Ω r φ ∧
        IsDoubleNullSolution 3 Λ T (fun p => Ω (w p)/(b*(-(w p).2)^(b-1)))
          (r ∘ w) (φ ∘ w) ∧
        ∀ p ∈ S,
          ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
            (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
            (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
          ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
            (1/2)*|p.1|^(RiiEps.energyTwo m)) ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          (∃ e, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
          |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2 := by
  obtain ⟨US,hUS,eS,heS,HS⟩ := rr64B1_prescribedSeed hn hΛ
  obtain ⟨UG,hUG,eG,heG,heG16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,HG⟩ :=
    RrChainC.rr64b1_prescribedStrongGeometry hn hΛ
  obtain ⟨UP,hUP,HP⟩ := firstStrip_compactPastCover hΛ
  let U := min US (min UG UP)
  let e := min eS eG
  refine ⟨U,lt_min hUS (lt_min hUG hUP),e,lt_min heS heG,
    (min_le_right _ _).trans heG16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he c t d a b m β K S I X P₀ a₀
  have hu' (L : ℝ) (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans hu.1,hu.2⟩
  have he' (L : ℝ) (hL : e ≤ L) : eps ∈ Ioo (0:ℝ) (min L (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hL le_rfl)⟩
  obtain ⟨hIn,η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData⟩ :=
    HS uIn (hu' US (min_le_left _ _)) V0 hV0 Ωb rb φb hSb hCb eps (he' eS (min_le_left _ _))
  obtain ⟨hCover,hRows⟩ := HG uIn (hu' UG ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (he' eG (min_le_right _ _)) X η hIn le_rfl
    a₀ XL Ωm rm φm hMix dev hMax hI hID hCI hData
  have he16 : eps ≤ 1/16 := (he' eG (min_le_right _ _)).2.le.trans ((min_le_left _ _).trans heG16)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have ha : 3/4 ≤ a := (Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1.le
  have hUnion := (HP c eps he.1 ha uIn (hu' UP ((min_le_right _ _).trans (min_le_right _ _)))
    X le_rfl).1
  change I ∪ S = P₀ at hUnion
  have hSD : S ⊆ dev.domain := (show S ⊆ P₀ from hUnion ▸ subset_union_right).trans hCover
  have hEq : S ∩ dev.domain = S := inter_eq_left.mpr hSD
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ha₁ : a < 1 := (Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.2.1.trans_lt hc1
  have hStrip := RrChainD.rr64b1_restrictAmbientFirstStrip hΛ he.1 hd hIn dev.solution hSD
  have hPower := (firstStripPower_solution_iff hΛ he.1 hd ha₁ 3).2 hStrip
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,?_⟩
  dsimp only [S,c] at hEq
  rw [hEq] at hRows
  exact hRows

end CriticalCollapse.RrChainB
