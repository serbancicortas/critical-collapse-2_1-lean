module

public import CriticalCollapse.Proofs.NonColl.SeamCorrectedSideRestriction
public import CriticalCollapse.Proofs.NonColl.SeamCorrectedInterior
public import CriticalCollapse.Proofs.NonColl.SeamOpenSideGeometry
public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem GammaCe EpsChainB RrChainB RrChainC Rrx294

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The actual clipped cone anomaly gives the two corrected open-side
solutions in the common chart. Each side lies in the whole corrected
strip and is in the closure of its interior. -/
theorem seamC3S1_prescribedCorrectedOpenSides
    {c Λ uIn eps z : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    (he : 0 < eps) (hIn : uIn < uEps eps)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hz : z < firstStripPowerV c eps (uEps eps)) :
    let t := uEps eps
    let B := firstStrip c Λ uIn eps
    let b := 1-(cEps c eps)^2
    let m := 1/(2*b)
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let T := F '' (P '' B)
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(b*(-(back q).2)^(b-1))*Real.exp (-H (inv q.2))
    let Sleft := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
    let Sright := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ioi t)
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd (P '' B) J →
    IsDoubleNullSolution 3 Λ B Ω r φ →
    (∀ p ∈ B, 0 < r p) →
    ∀ D ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ))),
      D ⊆ T ∧ IsDoubleNullSolution 3 Λ D O R Φ ∧
        (∀ q ∈ D, 0 < R q) ∧ D ⊆ closure (interior D) := by
  intro t B b m Vend J H₀ H χ P F T inv back R Φ O Sleft Sright hH hMaps hB hR
  let a := firstStripPowerV c eps t
  have ht := uEps_neg he
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hc ht
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 := hp.2.trans_lt hEnd
  have hb : 0 < b := sub_pos.mpr ha
  have hm : 0 < m := by dsimp [m]; positivity
  have hExp : 1/(2*m) = b := by
    dsimp only [m]
    field_simp
  have hPower {v : ℝ} (hv : v < 0) : firstStripPowerV c eps v = negativePowerChart b v := by
    change -|v|^(1/(2*m)) = _
    rw [hExp,abs_of_neg hv,negativePowerChart]
  have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have haEnd : a < Vend := by
    change firstStripPowerV c eps t < firstStripPowerV c eps (epsilonSeam c Λ eps)
    rw [hPower ht,hPower hEnd]
    exact hMono ht hEnd source.hab
  have hVend : Vend < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) _)
  have hRight : ContDiffOn ℝ 3 H (Icc a Vend) :=
    (rrF1T2_matchingConePowerAnomaly source hEnd hm).1
  have hLeft : ContDiffOn ℝ 3 H (Icc z a) := by
    have hConst : ContDiffOn ℝ 3 (fun _ => H₀ (outgoingPowerInverse m a)) (Icc z a) :=
      contDiffOn_const
    exact hConst.congr (fun _ hw => ite_eq_right (not_lt_of_ge hw.2))
  have hDense := seamC3S1_firstStripOpenSidesDense hΛ hc he hIn
  have hBoth {J' W : Set ℝ} (hW : IsOpen W)
      (hJ : J' ⊆ J) (hOrd : J'.OrdConnected) (hNt : J'.Nontrivial)
      (hSmooth : ContDiffOn ℝ 3 H J')
      (hMap : ∀ p ∈ B ∩ Prod.snd ⁻¹' W, (P p).2 ∈ J')
      (hCl : B ∩ Prod.snd ⁻¹' W ⊆ closure (interior (B ∩ Prod.snd ⁻¹' W))) :
      let D := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' W)
      D ⊆ T ∧ IsDoubleNullSolution 3 Λ D O R Φ ∧
        (∀ q ∈ D, 0 < R q) ∧ D ⊆ closure (interior D) := by
    intro D
    have hS := Model2.isDoubleNullSolution_mono hB inter_subset_left
      (hB.2.1.inter (hW.preimage continuous_snd))
    obtain ⟨hSol,hBack⟩ := seamC3S1_correctedSideRestriction (hz.trans haEnd)
      hb hH hJ hOrd hNt hSmooth (fun p hp => hNeg p hp.1) hMap hS
    refine ⟨?_,hSol,?_,?_⟩
    · rintro q ⟨p,hp,rfl⟩
      exact ⟨P p,mem_image_of_mem P hp.1,rfl⟩
    · rintro q ⟨p,hp,rfl⟩
      change 0 < r (back ((F ∘ P) p))
      rw [show back ((F ∘ P) p) = p from hBack p hp]
      exact hR p hp.1
    · exact seamC3S1_correctedImageInterior (hz.trans haEnd) hb hVend hH
        (fun p hp => hNeg p hp.1) (fun p hp => hJ (hMap p hp)) hCl
  have nontrivialIcc {l h : ℝ} (hlh : l < h) : (Icc l h).Nontrivial :=
    ⟨l,⟨le_rfl,hlh.le⟩,h,⟨hlh.le,le_rfl⟩,hlh.ne⟩
  have haPower : a = negativePowerChart b t := hPower ht
  intro D hD
  rcases show D = Sleft ∨ D = Sright by simpa only [mem_insert_iff,mem_singleton_iff] using hD with rfl | rfl
  · apply hBoth isOpen_Iio (J' := Icc z a) (fun _ hw => ⟨hw.1,hw.2.trans haEnd.le⟩)
      ordConnected_Icc (nontrivialIcc hz) hLeft ?_ hDense.2.1
    intro p hp
    refine ⟨(hMaps (mem_image_of_mem P hp.1)).1,?_⟩
    rw [show (P p).2 = negativePowerChart b p.2 from rfl, haPower]
    exact (hMono (hNeg p hp.1) ht hp.2).le
  · apply hBoth isOpen_Ioi (J' := Icc a Vend) (fun _ hw => ⟨hz.le.trans hw.1,hw.2⟩)
      ordConnected_Icc (nontrivialIcc haEnd) hRight ?_ hDense.2.2
    intro p hp
    refine ⟨?_,(hMaps (mem_image_of_mem P hp.1)).2⟩
    rw [show (P p).2 = negativePowerChart b p.2 from rfl, haPower]
    exact (hMono ht (hNeg p hp.1) hp.2).le

end CriticalCollapse.NonColl
