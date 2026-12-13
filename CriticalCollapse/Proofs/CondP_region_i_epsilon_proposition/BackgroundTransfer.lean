module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationData
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem B0 B0x287

/-- The barred background required by the predecessor interfaces can be
chosen independently of the barred fields in the frozen premise. Its paper
pullback agrees with the given fields on the full frozen paper domain. -/
theorem frozenRegionI_background_to_skeleton
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ {V₀ Cbg : ℝ} {Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ},
      IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ V > 0, ∃ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V) Ωb rb φb ∧
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) ∧
        ∀ p ∈ regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn,
          paperLapse n Ωb p = Ω2 p ∧ rb (toUV n p) = r p ∧ φb (toUV n p) = φ p := by
  obtain ⟨UD, hUD, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UB, VB, κ, C, CI, hUB, hVB, _, _, _, hB⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨min UD UB, lt_min hUD hUB, ?_⟩
  intro uIn hu V₀ Cbg Ω2 r φ Ω2V rV φV hBg
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1, hu.2⟩
  have huB : |uIn| ≤ UB := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  have hDom : regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn = b0D uIn :=
    hDomain _ (b0c_sq_eq n hn) uIn huD
  obtain ⟨Ωb, rb, φb, hSol, hMono, _⟩ := hB uIn VB huB hu.2 hVB le_rfl
  obtain ⟨hPaper, hDiag⟩ := CovRootA.covPaperCentre_fromSolution_of_inputs hn hu.2 hVB hSol
  have canonicalPos (p : ℝ × ℝ) (hp : p ∈ b0D uIn) (hlt : p.1 < p.2) :
      0 < rb (toUV n p) :=
    (div_pos (sub_pos.mpr hlt) (by norm_num : (0 : ℝ) < 2)).trans_le (hMono p hp).2.2
  have hBgSol := hBg.1 2 le_rfl
  have hCenter := hBg.2.1
  change IsDoubleNullSolution 2 Λ
    (regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn) Ω2 r φ at hBgSol
  change HasCenterData (regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn)
    (phiCenterLog (b0c n)) Ω2 r φ at hCenter
  rw [hDom] at hBgSol hCenter
  have hAgree (p : ℝ × ℝ) (hp : p ∈ b0D uIn) :
      paperLapse n Ωb p = Ω2 p ∧ rb (toUV n p) = r p ∧ φb (toUV n p) = φ p := by
    have hTri : CentreExt.centreTriangle p.1 p.2 ⊆ b0D uIn :=
      fun q hq => ⟨hp.1.trans hq.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩
    apply Gcc258.gtContC_compareAt hΛ (hPaper 2 le_rfl) hBgSol hp.2.1 hTri hTri canonicalPos
    · intro q hq hlt
      obtain ⟨hR, hZero⟩ := hCenter.1 q hq
      exact lt_of_le_of_ne hR (fun hz => hlt.ne (hZero.mp hz.symm))
    · intro t ht
      exact hDiag t ⟨hp.1.trans ht.1, ht.2.trans_lt hp.2.2⟩
    · intro t ht
      have hm := hTri (show (t, t) ∈ CentreExt.centreTriangle p.1 p.2 from
        ⟨ht.1, le_rfl, ht.2⟩)
      have H := hCenter.2 (t, t) hm rfl
      exact ⟨(hCenter.1 (t, t) hm).2.mpr rfl, H.1, H.2.2.2.2.1, H.2.1⟩
  refine ⟨VB, hVB, Ωb, rb, φb, hSol.1, ?_, fun p hp => hAgree p (hDom ▸ hp)⟩
  exact RiiOwnerA.riiBc_centerData_congr
    (fun p hp => (hAgree p hp).1)
    (fun p hp => (hAgree p hp).2.1)
    (fun p hp => (hAgree p hp).2.2) hCenter

/-- Once a skeleton supplies its own source fields, centre uniqueness
identifies them with the frozen paper fields on the original Region I strip. -/
theorem frozenRegionI_source_eq
    {n : ℕ} {c Λ uIn V₀ Cbg : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {Ω2 r φ Ω2V rV φV Ωs rs φs : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV)
    (hSol : IsDoubleNullSolution 2 Λ
      (Ri211.regionK (c^2) (NCData.curveCoeffEps c Λ 0) uIn) Ωs rs φs)
    (hCenter : HasCenterData (Ri211.regionK (c^2) (NCData.curveCoeffEps c Λ 0) uIn)
      (phiCenterLog c) Ωs rs φs) :
    ∀ p ∈ regionI c Λ uIn, Ωs p = Ω2 p ∧ rs p = r p ∧ φs p = φ p := by
  intro p hp
  let E := regionI c Λ uIn ∪ regionII c Λ uIn
  have hK : 0 < NCData.curveCoeffEps c Λ 0 := by
    unfold NCData.curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hRI := frozenRegionI_eq_regionK hc Λ uIn
  have hTri : CentreExt.centreTriangle p.1 p.2 ⊆ regionI c Λ uIn := by
    rw [hRI]
    exact Ri211.riaEs_region_triangle (sq_nonneg c) hK (hRI ▸ hp)
  have hTriE : CentreExt.centreTriangle p.1 p.2 ⊆ E :=
    hTri.trans subset_union_left
  have hBgSol : IsDoubleNullSolution 2 Λ E Ω2 r φ := hBg.1 2 le_rfl
  have hBgCenter : HasCenterData E (phiCenterLog c) Ω2 r φ := hBg.2.1
  rw [← hRI] at hSol hCenter
  have positiveRadius {D : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData D (phiCenterLog c) O R F) (q : ℝ × ℝ) (hq : q ∈ D)
      (hlt : q.1 < q.2) : 0 < R q :=
    lt_of_le_of_ne (h.1 q hq).1 (fun hz => hlt.ne ((h.1 q hq).2.mp hz.symm))
  have diag {D : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData D (phiCenterLog c) O R F)
      (hT : CentreExt.centreTriangle p.1 p.2 ⊆ D) (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      R (t, t) = 0 ∧ partialV D R (t, t) = 1 / 2 ∧ O (t, t) = 1 ∧
        F (t, t) = phiCenterLog c t := by
    have hm := hT (show (t, t) ∈ CentreExt.centreTriangle p.1 p.2 from
      ⟨ht.1, le_rfl, ht.2⟩)
    have H := h.2 (t, t) hm rfl
    exact ⟨(h.1 (t, t) hm).2.mpr rfl, H.1, H.2.2.2.2.1, H.2.1⟩
  exact Gcc258.gtContC_compareAt hΛ hSol hBgSol hp.2.2.1 hTri hTriE
    (positiveRadius hCenter) (positiveRadius hBgCenter) (diag hCenter hTri) (diag hBgCenter hTriE)

end CriticalCollapse.Cond
