module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedPastGeometry
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedScalarImprovement
public import CriticalCollapse.Proofs.RrChainC.FirstStripSublevelTransfer
public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastRadius

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData Elem EpsChainB B0 B0x287 Rrx294 Prio12

/-- RR-64-B1, GT-CONT §2.9. The prescribed mixed data improve all four
normalized sublevels together on the same covered compact-past test. -/
theorem rr64b1_prescribedNormalizedTestPast {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ H > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), ∀ X : ℝ,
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
      ∀ (D G : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let B := S ∩ D
      let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
      let T := F '' B
      let _L := F '' (S ∩ G)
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
      let _γ := Model2.renormLapse D Ω r
      let q₁ := fun p : ℝ × ℝ =>
        ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
          (∫ q in Q (F p), |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)))/|p.1|^(RiiEps.energyOne m)
      let q₂ := fun p : ℝ × ℝ =>
        (∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2)/|p.1|^(RiiEps.energyTwo m)
      let q₃ := fun p : ℝ × ℝ =>
        |p.1|^(-β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)*
          |Ω p/max (partialV D r p) (1/8)-gammaA d Λ p|
      let q₄ := fun p : ℝ × ℝ =>
        |p.1|^(-β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))⁻¹*|partialV D r p-dvRA d Λ p|
      let q : Fin 4 → (ℝ × ℝ) → ℝ := ![q₁,q₂,q₃,q₄]
      uIn < t → IsBPast P G → S ⊆ P → G ⊆ D → IsBPast P D →
      (∃ O, IsOpen O ∧ D = O ∩ P) → IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ B, 0 < r p) → UniqueDiffOn ℝ B →
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ B) →
      (∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1) →
      (∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1/2) ∧
      (∀ p ∈ G ∩ S, |p.1|/4 ≤ r p ∧ Ω p ≤ H*|p.1|^a*|p.2|^(-a)) := by
  have hc := b0c_sq_eq n hn
  obtain ⟨UM,hUM,eM,heM,A,hA,HM⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨UB,hUB,Cr,hCr,H,hH,Cu,hCu,HB⟩ := rr64b1_testPastGeometry n (b0c n) Λ A hn hc hΛ hA
  obtain ⟨UG,hUG,eG,heG,Cγ,hCγ,Cd,hCd,HG⟩ := rr64b1_prescribedPastGeometry hn hΛ
  obtain ⟨US,hUS,eS,heS,HS⟩ := rr64b1_prescribedScalarImprovement hn hΛ hCr.le hCu.le hCd.le
  obtain ⟨UZ,hUZ,eZ,heZ,_,HZ⟩ := rr64b1_geometricSublevelTransfer n (b0c n) Λ hn hc hΛ
  let U := min (min UM UB) (min UG (min US UZ))
  let e := min (min eM eG) (min eS (min eZ (1/16)))
  refine ⟨U,lt_min (lt_min hUM hUB) (lt_min hUG (lt_min hUS hUZ)),
    e,lt_min (lt_min heM heG) (lt_min heS (lt_min heZ (by norm_num))),?_,H,hH,?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he X c t d a b m β K S P I D G Ω r φ
    B F T L VC uC Q w θ φC Φ ψ f g γ q₁ q₂ q₃ q₄ q
    hIn hPast hSP hGD hDpast hOpen hSol hRad hB hI hID hCI hTrace hMatch hWeak
  have huCut (Y : ℝ) (hY : U ≤ Y) : uIn ∈ Ico (-Y) 0 :=
    ⟨(neg_le_neg hY).trans hu.1,hu.2⟩
  have heCut (Y : ℝ) (hY : e ≤ Y) : eps ∈ Ioo (0:ℝ) (min Y (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hY le_rfl)⟩
  have heG' : eps ∈ Ioc (0:ℝ) (1/16) :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩
  have hGeom (p : ℝ × ℝ) (hp : p ∈ S ∩ G) :=
    HZ eps ⟨he.1,he.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩ uIn
      (huCut UZ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      p hp.1 (Ω p) (partialV D r p)
      (by
        have h : q₃ p ≤ 1 := hWeak 2 p ⟨hp.2,hp.1⟩
        simpa only [q₃,inv_inv] using h)
      (show q₄ p ≤ 1 from hWeak 3 p ⟨hp.2,hp.1⟩)
  have hWeakGeom (p) (hp : p ∈ S ∩ G) :
      |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
      |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) :=
    ⟨(hGeom p hp).2.1,(hGeom p hp).2.2.1⟩
  have hWeakEnergy (z : ℝ × ℝ) (hz : z ∈ L) :
      (∫ W in VC z.1..z.2, (g (z.1,W))^2) +
        (∫ p in Q z, |p.1|⁻¹*(g p)^2 ∂(volume.prod volume)) ≤ |z.1|^(RiiEps.energyOne m) ∧
      (∫ x in z.1..uC z.2, |x|^a*(f (x,z.2))^2) ≤ |z.1|^(RiiEps.energyTwo m) := by
    obtain ⟨p,hp,rfl⟩ := hz
    have hx := abs_pos.mpr (hp.1.1.2.1.trans_lt (uEps_neg he.1)).ne
    have h₁ : q₁ p ≤ 1 := hWeak 0 p ⟨hp.2,hp.1⟩
    have h₂ : q₂ p ≤ 1 := hWeak 1 p ⟨hp.2,hp.1⟩
    exact ⟨by simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp h₁,
      by simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp h₂⟩
  have hRows := HM uIn (huCut UM ((min_le_left _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eM ((min_le_left _ _).trans (min_le_left _ _)))
    hI hID hSol hCI hTrace
  have hBounds := HB eps heG' uIn (huCut UB ((min_le_left _ _).trans (min_le_right _ _)))
    X D G Ω r φ hPast hSP hGD (LocRi191.gtContU_solution_two hSol)
    (fun u hu => ⟨(hRows u hu).2.2.1,(hRows u hu).2.2.2.1⟩) hWeakGeom
  have hImproved := HG uIn (huCut UG ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eG ((min_le_left _ _).trans (min_le_right _ _)))
    X D G Ω r φ hIn hPast hSP hGD hSol hB hI hID hCI hTrace hWeakGeom hWeakEnergy
  have hEnergy := HS uIn (huCut US ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eS ((min_le_right _ _).trans (min_le_left _ _)))
    hIn hSP hGD hDpast hPast hOpen hSol hRad hI hID hCI hTrace hMatch
    (fun p hp => ⟨(hBounds p hp).2.1,(hBounds p hp).1.2.1,
      (hBounds p hp).2.2.2.1,(hImproved p hp).2.2.2.1⟩) hWeakEnergy
  refine ⟨?_,fun p hp => ⟨(hBounds p ⟨hp.2,hp.1⟩).2.1,(hBounds p ⟨hp.2,hp.1⟩).1.2.2.2⟩⟩
  intro i p hp
  have hp' : p ∈ S ∩ G := ⟨hp.2,hp.1⟩
  have hx := abs_pos.mpr (hp.2.1.2.1.trans_lt (uEps_neg he.1)).ne
  have hs := hEnergy (F p) (mem_image_of_mem F hp')
  obtain ⟨h₃,h₄⟩ := (hGeom p hp').2.2.2 (hImproved p hp').2.2.1 (hImproved p hp').2.2.2.2.2
  fin_cases i
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hs.1
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hs.2
  · change q₃ p ≤ 1/2
    simpa only [q₃,inv_inv] using h₃
  · exact h₄

end CriticalCollapse.RrChainC
