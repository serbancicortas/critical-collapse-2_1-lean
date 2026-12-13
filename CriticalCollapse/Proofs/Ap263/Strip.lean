module

public import CriticalCollapse.Proofs.Ap263.ConeData
public import CriticalCollapse.Proofs.C3xCont212.RectangleData
public import CriticalCollapse.Proofs.LocRi191.EdgeData
public import CriticalCollapse.Proofs.LocRi191.StripWidth

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Goursat GtCore148 Gt10Fix169 GtChain176 LocRi191 C3xCont212

/--: the corner-solution data on B_max. -/
noncomputable def cornerTraceDatum (δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (r (u,δ/2),Real.log (Ω (u,δ/2)),φ (u,δ/2))

/--: 2r0 is the minimum of the compact B_max
radius minimum and delta/4. This replaces the unsupported delta/8 gap. -/
noncomputable def forwardStripRadius (δ : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  min (sInf ((fun u : ℝ => r (u,δ/2)) '' Icc 0 (δ/4))) (δ/4) / 2

/--: M_B is fixed using the full B_max and full
cone segment before eta is selected. -/
noncomputable def forwardStripNorm (rIn δ : ℝ) (φd : ℝ → ℝ)
    (Ω r φ : ℝ × ℝ → ℝ) : ℝ :=
  gt10DataNorm 0 (δ/4) (δ/2) (2*rIn) (cornerTraceDatum δ Ω r φ) (forwardConeDatum rIn φd)

/--: the noncircular strip width eta. -/
noncomputable def forwardStripWidth (Λ rIn δ : ℝ) (φd : ℝ → ℝ)
    (Ω r φ : ℝ × ℝ → ℝ) : ℝ :=
  min (δ/4) (aStarGT10 |Λ| (forwardStripRadius δ r) (2*rIn-δ/2)
    (forwardStripNorm rIn δ φd Ω r φ))

/-- Graph node GT-LE-OPEN: the compact
corner trace has exactly the regularity and Ray data required by GT-11;
the source compact minimum radius is strictly positive. -/
theorem gtLeOpen_cornerTrace {Λ δ : ℝ} {φd : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hδ : 0 < δ)
    (hc : IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ω r φ) :
    ContDiffOn ℝ 2 (cornerTraceDatum δ Ω r φ) (Icc 0 (δ/4)) ∧
    ContDiffOn ℝ 3 (fun u => (cornerTraceDatum δ Ω r φ u).1) (Icc 0 (δ/4)) ∧
    (∀ u ∈ Icc 0 (δ/4), edgeRay (Icc 0 (δ/4)) (cornerTraceDatum δ Ω r φ) u = 0) ∧
    0 < forwardStripRadius δ r ∧
    2 * forwardStripRadius δ r ≤ δ/4 ∧
    (∀ u ∈ Icc 0 (δ/4), 2 * forwardStripRadius δ r ≤ r (u,δ/2)) := by
  let Q := Icc 0 (δ/4) ×ˢ Icc (δ/2) (3*δ/4)
  have hu : 0 < δ/4 := by positivity
  have hv : δ/2 < 3*δ/4 := by linarith
  have hsub : Q ⊆ domainOfDependence (δ/2) := by
    intro p hp
    exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1],by change p.2 ≤ 2*(δ/2); linarith [hp.2.2]⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hs := Model2.isDoubleNullSolution_mono hc.2.2.2.2.2.1 hsub hQ
  have hs' : IsDoubleNullSolution 2 Λ (uIcc 0 (δ/4) ×ˢ uIcc (δ/2) (3*δ/4)) Ω r φ := by
    simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hs
  obtain ⟨hB,_,hrB,_,hRayB,_⟩ := gt23_rectangle_edgeData hu.ne hv.ne hs'
  have hB' : ContDiffOn ℝ 2 (cornerTraceDatum δ Ω r φ) (Icc 0 (δ/4)) := by
    change ContDiffOn ℝ 2 (fun u => (r (u,δ/2),Real.log (Ω (u,δ/2)),φ (u,δ/2))) (Icc 0 (δ/4))
    simpa [uIcc_of_le hu.le] using hB
  have hrB' : ContDiffOn ℝ 3 (fun u => (cornerTraceDatum δ Ω r φ u).1) (Icc 0 (δ/4)) := by
    simpa [uIcc_of_le hu.le,cornerTraceDatum] using hrB
  have hpos : ∀ u ∈ Icc 0 (δ/4), 0 < r (u,δ/2) := by
    intro u hu'
    have hp : (u,δ/2) ∈ domainOfDependence (δ/2) :=
      ⟨hu'.1,by linarith [hu'.2],by change δ/2 ≤ 2*(δ/2); linarith⟩
    have hh := hc.2.2.2.2.2.2.1 (u,δ/2) hp
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun he => by
      have he' : u = δ/2 := hh.2.mp he
      linarith [hu'.2]))
  obtain ⟨u,hu',humin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu.le) hB'.fst.continuousOn
  have hmin : sInf ((fun u : ℝ => r (u,δ/2)) '' Icc 0 (δ/4)) = r (u,δ/2) := by
    apply le_antisymm
    · exact csInf_le ⟨0,by rintro y ⟨t,ht,rfl⟩; exact (hpos t ht).le⟩ ⟨u,hu',rfl⟩
    · exact le_csInf ⟨r (u,δ/2),u,hu',rfl⟩ (by rintro y ⟨t,ht,rfl⟩; exact humin ht)
  have he : forwardStripRadius δ r = min (r (u,δ/2)) (δ/4) / 2 := by
    unfold forwardStripRadius
    rw [hmin]
  refine ⟨hB',hrB',?_,?_,?_,?_⟩
  · change ∀ u ∈ Icc 0 (δ/4), edgeRay (Icc 0 (δ/4))
      (fun u => (r (u,δ/2),Real.log (Ω (u,δ/2)),φ (u,δ/2))) u = 0
    simpa only [uIcc_of_le hu.le] using hRayB
  · rw [he]
    exact div_pos (lt_min (hpos u hu') hu) (by norm_num)
  · rw [he]
    linarith [min_le_right (r (u,δ/2)) (δ/4)]
  · intro t ht
    rw [he]
    have hh := (min_le_left (r (u,δ/2)) (δ/4)).trans (humin ht)
    change min (r (u,δ/2)) (δ/4) ≤ r (t,δ/2) at hh
    linarith

/-- Graph node GT-LE-OPEN: GT-11 constructs the
positive-radius strip with the exact source eta, using M_B from the fixed
full traces. Radius and full characteristic data are included directly. -/
theorem gtLeOpen_strip {Λ rIn δ : ℝ} {φd : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hr : 0 < rIn) (hδ : 0 < δ) (hδR : δ < 2*rIn)
    (hφd : ContDiffOn ℝ 2 φd (Icc 0 rIn))
    (hc : IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ω r φ) :
    let η := forwardStripWidth Λ rIn δ φd Ω r φ
    0 < η ∧ η ≤ δ/4 ∧
    ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 2 Λ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      (∀ p ∈ Icc 0 η ×ˢ Icc (δ/2) (2*rIn), forwardStripRadius δ r ≤ (X p).1) ∧
      (∀ v ∈ Icc (δ/2) (2*rIn), X (0,v) = forwardConeDatum rIn φd v) ∧
      (∀ u ∈ Icc 0 η, X (u,δ/2) = cornerTraceDatum δ Ω r φ u) := by
  intro η
  let XB := cornerTraceDatum δ Ω r φ
  let XL := forwardConeDatum rIn φd
  let r₀ := forwardStripRadius δ r
  let MB := forwardStripNorm rIn δ φd Ω r φ
  obtain ⟨hB,hrB,hRayB,hr₀,hr₀δ,_⟩ := gtLeOpen_cornerTrace hδ hc
  obtain ⟨hLall,hrLall,hRayLall⟩ := forwardConeDatum_regular hr hφd
  have hu : 0 < δ/4 := by positivity
  have hv : δ/2 < 2*rIn := by linarith
  have hsubL : Icc (δ/2) (2*rIn) ⊆ Icc 0 (2*rIn) := Icc_subset_Icc (by positivity) le_rfl
  have hBui : ContDiffOn ℝ 2 XB (uIcc 0 (δ/4)) := by simpa only [uIcc_of_le hu.le] using hB
  have hLui : ContDiffOn ℝ 2 XL (uIcc (δ/2) (2*rIn)) := by
    simpa only [uIcc_of_le hv.le] using hLall.mono hsubL
  obtain ⟨hMB,hBN,hBdN,hLN,hLdN⟩ := gt10DataNorm_facts hu.ne hv.ne (by norm_num : 2 ≤ 2) hBui hLui
  have hMB' : 0 ≤ MB := hMB
  have ha : 0 < aStarGT10 |Λ| r₀ (2*rIn-δ/2) MB :=
    aStarGT10_pos (abs_nonneg _) hr₀ (by linarith) hMB'
  have hη : 0 < η := lt_min hu ha
  have hηδ : η ≤ δ/4 := min_le_left _ _
  have hsubB : Icc 0 η ⊆ Icc 0 (δ/4) := Icc_subset_Icc_right hηδ
  have hUs := uniqueDiffOn_Icc hη
  have hUl := uniqueDiffOn_Icc hu
  have hdB : EqOn (derivWithin XB (Icc 0 η)) (derivWithin XB (Icc 0 (δ/4))) (Icc 0 η) := by
    intro u hu'
    exact derivWithin_subset hsubB (hUs u hu') (hB.differentiableOn (by norm_num) u (hsubB hu'))
  have hNs : gt10DataNorm 0 η (δ/2) (2*rIn) XB XL ≤ MB := by
    apply gt23_dataNorm_upper
    · intro u hu'
      apply hBN u
      simpa only [uIcc_of_le hu.le] using hsubB (by simpa only [uIcc_of_le hη.le] using hu')
    · intro u hu'
      have hum : u ∈ Icc 0 η := by simpa only [uIcc_of_le hη.le] using hu'
      have ee : derivWithin XB (uIcc 0 η) u = derivWithin XB (uIcc 0 (δ/4)) u := by
        simpa only [uIcc_of_le hη.le,uIcc_of_le hu.le] using hdB hum
      rw [ee]
      exact hBdN u (by simpa only [uIcc_of_le hu.le] using hsubB hum)
    · exact hLN
    · exact hLdN
  have hcorner : XB 0 = XL (δ/2) := forwardConeDatum_agrees hδ hδR.le hφd hc _
    ⟨by positivity,by linarith⟩
  have hrdata : ∀ v ∈ uIcc (δ/2) (2*rIn), 2*r₀ ≤ (XL v).1 := by
    intro v hv'
    have hv' : v ∈ Icc (δ/2) (2*rIn) := by simpa only [uIcc_of_le hv.le] using hv'
    change 2*r₀ ≤ v/2
    linarith [hv'.1]
  obtain ⟨a,ha',heq,_,hget⟩ := gt11 (Λ := Λ) hη.ne hv.ne hr₀ hcorner hrdata 2 (by norm_num)
    (by simpa [uIcc_of_le hη.le,XB] using hB.mono hsubB) hLui
    (by simpa [uIcc_of_le hη.le,XB] using hrB.mono hsubB)
    (by simpa [uIcc_of_le hv.le,XL] using hrLall.mono hsubL)
    (fun u hu' => by
      have hum : u ∈ Icc 0 η := by simpa only [uIcc_of_le hη.le] using hu'
      simpa only [uIcc_of_le hη.le] using
        (gtContR0_edgeRay_restrict hsubB hUs hUl hB hum).trans (hRayB u (hsubB hum)))
    (fun v hv' => by
      have hvm : v ∈ Icc (δ/2) (2*rIn) := by simpa only [uIcc_of_le hv.le] using hv'
      simpa only [uIcc_of_le hv.le] using
        (gtContR0_edgeRay_restrict hsubL (uniqueDiffOn_Icc hv)
          (uniqueDiffOn_Icc (by linarith : 0 < 2*rIn)) hLall hvm).trans (hRayLall v (hsubL hvm)))
  have hNs0 := (gt10DataNorm_facts hη.ne hv.ne (by norm_num : 2 ≤ 2)
    (by simpa [uIcc_of_le hη.le,XB] using hB.mono hsubB) hLui).1
  have hmono := aStarGT10_mono (le_refl |Λ|) (abs_nonneg Λ) (le_refl r₀) hr₀
    (le_refl (2*rIn-δ/2)) (by linarith : 0 ≤ 2*rIn-δ/2) hNs hNs0
  have hshort : |η-0| ≤ a := by
    rw [heq,abs_of_pos (sub_pos.mpr hv)]
    have hh : η ≤ aStarGT10 |Λ| r₀ (2*rIn-δ/2) MB := min_le_right _ _
    simpa only [sub_zero,abs_of_pos hη,neg_sub] using hh.trans hmono
  obtain ⟨X,hX,hpos,hXL,hXB,_⟩ := hget hshort
  refine ⟨hη,hηδ,X,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_le hη.le,uIcc_of_le hv.le] using hX
  · simpa only [uIcc_of_le hη.le,uIcc_of_le hv.le] using hpos
  · simpa only [uIcc_of_le hv.le] using hXL
  · simpa only [uIcc_of_le hη.le] using hXB

end CriticalCollapse.Ap263
