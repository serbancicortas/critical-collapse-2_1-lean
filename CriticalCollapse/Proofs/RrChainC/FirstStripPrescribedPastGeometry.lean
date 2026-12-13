module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedApproximateGradient
public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastScalarBulk
public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastGeometryImproved

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Geom NCData Elem B0 B0x287 Rrx294 EpsChainB Prio12

/-- RR-64-B1, L.1582–1640. Both strong geometric improvements follow
on the same covered first-strip past using the prescribed Region I
overlap and the weak scalar and geometric sublevels. -/
theorem rr64b1_prescribedPastGeometry {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ Cγ > 0, ∃ Cr > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)), ∀ X : ℝ,
      let t := uEps eps
      let c := b0c n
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
      let L := F '' (S ∩ G)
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
      uIn < t → IsBPast P G → S ⊆ P → G ⊆ D →
      IsDoubleNullSolution 3 Λ D Ω r φ → UniqueDiffOn ℝ B →
      UniqueDiffOn ℝ I → I ⊆ D → HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      (∀ p ∈ S ∩ G,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      (∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^(RiiEps.energyOne m) ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^(RiiEps.energyTwo m)) →
      ∀ p ∈ S ∩ G,
        |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
        |γ p/gammaA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        (∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        |partialV D r p/dvRA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |partialV D r p-dvRA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) := by
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨UA,hUA,eA,heA,M,hM,HA⟩ := rr64b1_prescribedApproximateGradient hn hΛ
  obtain ⟨UR,hUR,eR,heR,A,hA,HR⟩ := rr64b1_prescribedSweepRows hn hΛ
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  obtain ⟨Cφ,hCφ,HB⟩ := rr64b1_testPastScalarBulk hnR hΛ hM.le
  obtain ⟨UG,hUG,Cγ,hCγ,Cr,hCr,HG⟩ := rr64b1_testPastGeometryImproved hn hc hΛ hA hCφ.le
  let U := min UA (min UR (min UG 1))
  let e := min eA (min eR (min eW (1/16)))
  refine ⟨U,lt_min hUA (lt_min hUR (lt_min hUG one_pos)),e,
    lt_min heA (lt_min heR (lt_min heW (by norm_num))),Cγ,hCγ,Cr,hCr,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he X t c d a b m β K S P I D G Ω r φ B F T L
    VC uC Q w θ φC Φ ψ f g γ hIn hPast hSP hGD hSol hB hI hID hCI hTrace hWeak hEnergy
  have huCut (Y : ℝ) (hY : U ≤ Y) : uIn ∈ Ico (-Y) 0 :=
    ⟨(neg_le_neg hY).trans hu.1,hu.2⟩
  have heCut (Y : ℝ) (hY : e ≤ Y) : eps ∈ Ioo (0:ℝ) (min Y (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hY le_rfl)⟩
  have hu₁ : |uIn| ≤ 1 := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have heW' : eps ∈ Icc (0:ℝ) eW :=
    ⟨he.1.le,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have heG : eps ∈ Ioc (0:ℝ) (1/16) :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩
  obtain ⟨ha,ha₁,hm,hmn,_⟩ := HW c hc' eps heW'
  have hm' : (15/4:ℝ) ≤ m := by
    change (n:ℝ)-0.02 ≤ m at hm
    linarith only [hnR,hm]
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb := sub_pos.mpr ha₁
  have hNeg (q : ℝ × ℝ) (hq : q ∈ B) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hd q hq.1
  have hT : UniqueDiffOn ℝ T :=
    (negativePowerChart_nullReparam hb hNeg 2).uniqueDiffOn_image (by norm_num) hB
  obtain ⟨hΦ,hGrad⟩ := HA uIn (huCut UA (min_le_left _ _)) V0 hV0 Ωb rb φb hSb hCb
    eps (heCut eA (min_le_left _ _)) hIn hI hID hSol hCI hTrace
    T (image_mono (inter_subset_left : B ⊆ S)) hT
  have hLT : L ⊆ T := image_mono (inter_subset_inter_right _ hGD)
  have hSol₂ := LocRi191.gtContU_solution_two hSol
  have hBulk := HB (c := c) (uIn := uIn) he.1 hu₁ hSP hPast hGD
    ha ha₁ hm' hmn (Φ := Φ) hSol₂ hB hΦ (fun q hq => by
      obtain ⟨hU,hV⟩ := hGrad q (hLT hq)
      exact ⟨hU,hV.trans_eq (by ring)⟩) hEnergy
  have hR := HR uIn (huCut UR ((min_le_right _ _).trans (min_le_left _ _)))
    V0 hV0 Ωb rb φb hSb hCb eps (heCut eR ((min_le_right _ _).trans (min_le_left _ _)))
    hI hID hSol hCI hTrace
  exact HG uIn (huCut UG ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    eps heG X D G Ω r φ hPast hSP hGD hSol₂ (fun u hu => (hR u hu).2.2) hWeak hBulk

end CriticalCollapse.RrChainC
