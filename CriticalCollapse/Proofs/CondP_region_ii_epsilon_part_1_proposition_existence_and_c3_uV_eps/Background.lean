module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 GammaCe NCData Ri211
set_option autoImplicit false

/-- Centre uniqueness identifies the paper pullback of the landed full-cone
background with the fields of the frozen background on the whole negative cone. -/
theorem firstStrip_background_to_RIIE1
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ {V₀ Cbg : ℝ} {Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ},
      IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ V > 0, ∃ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V) Ωb rb φb ∧
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) ∧
        ∀ p ∈ b0D uIn,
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
  refine ⟨VB, hVB, Ωb, rb, φb, hSol.1, ?_, hAgree⟩
  exact RiiOwnerA.riiBc_centerData_congr
    (fun p hp => (hAgree p hp).1)
    (fun p hp => (hAgree p hp).2.1)
    (fun p hp => (hAgree p hp).2.2) hCenter

/-- Reuse the background on the prescribed Region I domain while keeping the
perturbed fields and their cone data from the first-strip development. -/
noncomputable def firstStrip_sourceWithBackground {n : ℕ} {Λ uIn V₀ Cbg t X eps : ℝ}
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb)
    (hDom : regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn = b0D uIn)
    (hΛ : Λ < 0)
    (source : NonCollapsingSolutionData t X eps Λ)
    (hSource : source.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0) uIn)
    (hr : ∀ v ∈ Icc t X, source.radiusEps (t,v) = rb (toUV n (t,v)))
    (hφ : ∀ v ∈ Icc t X, source.phiEps (t,v) = (1-eps)*φb (toUV n (t,v))) :
    NonCollapsingSolutionData t X eps Λ := by
  let rb' := rb ∘ toUV n
  have hSub : source.domain ⊆ b0D uIn := by
    rw [hSource]
    intro p hp
    have hK : 0 < curveCoeffEps (b0c n) Λ 0 := RrChainA.rrP_curveCoefficient_pos hΛ
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.trans_lt (neg_lt_zero.mpr
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hSol : IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ωb)
      rb' (φb ∘ toUV n) := hDom ▸ hBg.1 3 (by norm_num)
  have hPos : ∀ p ∈ b0D uIn, 0 < partialV (b0D uIn) rb' p :=
    hDom ▸ hBg.2.2.2.2.2.1
  have hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) rb' (φb ∘ toUV n) := hDom ▸ hBg.2.1
  have hderiv (p : ℝ × ℝ) (hp : p ∈ source.domain) :
      partialV source.domain rb' p = partialV (b0D uIn) rb' p :=
    Model2.partialV_subset hSub source.solution.2.1 hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))
  have ht := source.cone t ⟨le_rfl, source.hab.le⟩
  have hVertex := hCenter.2 (t,t) (hSub ht) rfl
  exact { source with
    OmegaSq := paperLapse n Ωb
    radius := rb'
    phi := φb ∘ toUV n
    solution := Model2.isDoubleNullSolution_mono hSol hSub source.solution.2.1
    radius_data := hr
    scalar_data := hφ
    dRadius_pos := fun v hv => (hderiv _ (source.cone v hv)).trans_gt (hPos _ (hSub (source.cone v hv)))
    Omega_vertex := hVertex.2.2.2.2.1
    dRadius_vertex := (hderiv _ ht).trans hVertex.1 }

end CriticalCollapse.Cond
