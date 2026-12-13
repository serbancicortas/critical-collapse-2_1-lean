module

public import CriticalCollapse.Proofs.NonColl.SeamPhysicalSliceBounds
public import CriticalCollapse.Proofs.NonColl.SeamPrescribedCorrectedSides

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory NCData Elem GammaCe EpsChainB RrChainB RrChainC Rrx294

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, physical slice bounds).
The actual clipped anomaly is smooth on each closed outgoing half-interval.
The bound on both corrected open sides therefore yields a single physical
integrable majorant for all four indicator-weighted commuted sources. -/
theorem seamC3S1_prescribedPhysicalSliceDominators
    {c Λ uIn eps z : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    (he : 0 < eps)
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
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(b*(-(back q).2)^(b-1))*Real.exp (-H (inv q.2))
    let Sleft := B ∩ Prod.snd ⁻¹' Iio t
    let Sright := B ∩ Prod.snd ⁻¹' Ioi t
    let V (D : Set (ℝ × ℝ)) := partialV D
    let U (D : Set (ℝ × ℝ)) := partialU D
    let M := fun D => U D (V D Φ)
    let N := fun D => U D (V D R)
    let G₁ := fun D q => -(V D R q * U D Φ q) / (2 * Real.sqrt (R q))
    let G₂ := fun D q => (-3*V D R q*M D q - N D q*V D Φ q - V D (V D R) q*U D Φ q) /
      (2 * Real.sqrt (R q))
    let G₃ := fun D q => (-5*V D R q*V D (M D) q - 4*V D (V D R) q*M D q - 2*N D q*V D (V D Φ) q -
      V D (N D) q*V D Φ q - V D (V D (V D R)) q*U D Φ q) / (2 * Real.sqrt (R q))
    let L₁ := fun D q => -(U D Φ q*V D Φ q) + Λ/2*O q
    let L₂ := fun D q => -(U D Φ q*V D (V D Φ) q + M D q*V D Φ q) + Λ/2*V D O q
    let L₃ := fun D q => -(U D Φ q*V D (V D (V D Φ)) q + 2*M D q*V D (V D Φ) q +
      V D (M D) q*V D Φ q) + Λ/2*V D (V D O) q
    let v (D : Set (ℝ × ℝ)) := partialV D
    let u (D : Set (ℝ × ℝ)) := partialU D
    let m₀ := fun D => u D (v D φ)
    let n₀ := fun D => u D (v D r)
    let g₂ := fun D p => (-3*v D r p*m₀ D p - n₀ D p*v D φ p - v D (v D r) p*u D φ p) / (2 * Real.sqrt (r p))
    let l₂ := fun D p => -(u D φ p*v D (v D φ) p + m₀ D p*v D φ p) + Λ/2*v D Ω p
    let g₃ := fun D p => (-5*v D r p*v D (m₀ D) p - 4*v D (v D r) p*m₀ D p - 2*n₀ D p*v D (v D φ) p -
      v D (n₀ D) p*v D φ p - v D (v D (v D r)) p*u D φ p) / (2 * Real.sqrt (r p))
    let l₃ := fun D p => -(u D φ p*v D (v D (v D φ)) p + 2*m₀ D p*v D (v D φ) p + v D (m₀ D) p*v D φ p) + Λ/2*v D (v D Ω) p
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd (P '' B) J →
    IsDoubleNullSolution 3 Λ B Ω r φ →
    ∀ K₁ K : ℝ, 0 ≤ K₁ → 0 ≤ K →
    (∀ S ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ))),
      let D := (F ∘ P) '' S
      ∀ q ∈ D, |G₁ D q| ≤ K₁ ∧ |L₁ D q| ≤ K₁) →
    (∀ S ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ))),
      let D := (F ∘ P) '' S
      ∀ x y w : ℝ, (∀ s ∈ Ioc x y, (s,w) ∈ D) → ∀ s : ℝ,
      ‖(Ioc x y).indicator (fun t => G₂ D (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => L₂ D (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => G₃ D (t,w)) s‖ ≤ K ∧
      ‖(Ioc x y).indicator (fun t => L₃ D (t,w)) s‖ ≤ K) →
    ∃ C ≥ 0, (∀ x y : ℝ, IntervalIntegrable (fun _ : ℝ => C) volume x y) ∧
    ∀ S ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ))),
      ∀ x y w : ℝ, (∀ s ∈ Ioc x y, (s,w) ∈ S) → ∀ s : ℝ,
      ‖(Ioc x y).indicator (fun t => g₂ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₂ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => g₃ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₃ S (t,w)) s‖ ≤ C := by
  intro t B b m Vend J H₀ H χ P F inv back R Φ O Sleft Sright V U M N G₁ G₂ G₃ L₁ L₂ L₃
    v u m₀ n₀ g₂ l₂ g₃ l₃ hH hMaps hB K₁ K hK₁ hK hFirst hCorr
  let a := firstStripPowerV c eps t
  have ht := uEps_neg he
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 := hp.2.trans_lt hEnd
  have hb : 0 < b := sub_pos.mpr ha
  have hm : 0 < m := by dsimp [m]; positivity
  have hExp : 1/(2*m) = b := by dsimp only [m]; field_simp
  have hPower {w : ℝ} (hw : w < 0) :
      firstStripPowerV c eps w = negativePowerChart b w := by
    change -|w|^(1/(2*m)) = _
    rw [hExp,abs_of_neg hw,negativePowerChart]
  have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have haEnd : a < Vend := by
    change firstStripPowerV c eps t < firstStripPowerV c eps (epsilonSeam c Λ eps)
    rw [hPower ht,hPower hEnd]
    exact hMono ht hEnd source.hab
  have hVend : Vend < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) _)
  have hRight : ContDiffOn ℝ 3 H (Icc a Vend) :=
    (rrF1T2_matchingConePowerAnomaly source hEnd hm).1
  have hLeft : ContDiffOn ℝ 3 H (Icc z a) :=
    contDiffOn_const.congr (fun _ hw => ite_eq_right (not_lt_of_ge hw.2))
  have haPower : a = negativePowerChart b t := hPower ht
  have onSide {W : Set ℝ} (hW : IsOpen W) {l h : ℝ} (hlh : l < h)
      (hJ : Icc l h ⊆ J) (hSmooth : ContDiffOn ℝ 3 H (Icc l h))
      (hMap : ∀ p ∈ B ∩ Prod.snd ⁻¹' W, (P p).2 ∈ Icc l h)
      (hs : B ∩ Prod.snd ⁻¹' W ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ)))) := by
    have hS := Model2.isDoubleNullSolution_mono hB inter_subset_left
      (hB.2.1.inter (hW.preimage continuous_snd))
    exact seamC3S1_physicalSliceDominators (S := B ∩ Prod.snd ⁻¹' W)
      (hz.trans haEnd) hb hVend hlh hH hJ hSmooth (fun p hp => hNeg p hp.1)
      hMap hS K₁ K hK₁ hK (hFirst _ hs) (hCorr _ hs)
  obtain ⟨Cl,hCl,_,hMinus⟩ := onSide (W := Iio t) (l := z) (h := a) isOpen_Iio hz
    (fun _ hw => ⟨hw.1,hw.2.trans haEnd.le⟩) hLeft (by
      intro p hp
      refine ⟨(hMaps (mem_image_of_mem P hp.1)).1,?_⟩
      rw [show (P p).2 = negativePowerChart b p.2 from rfl,haPower]
      exact (hMono (hNeg p hp.1) ht hp.2).le) (by simp [Sleft])
  obtain ⟨Cr,hCr,_,hPlus⟩ := onSide (W := Ioi t) (l := a) (h := Vend) isOpen_Ioi haEnd
    (fun _ hw => ⟨hz.le.trans hw.1,hw.2⟩) hRight (by
      intro p hp
      refine ⟨?_,(hMaps (mem_image_of_mem P hp.1)).2⟩
      rw [show (P p).2 = negativePowerChart b p.2 from rfl,haPower]
      exact (hMono ht (hNeg p hp.1) hp.2).le) (by simp [Sright])
  refine ⟨max Cl Cr,hCl.trans (le_max_left _ _),fun _ _ => intervalIntegrable_const,?_⟩
  intro S hS x y w hSlice s
  rcases show S = Sleft ∨ S = Sright by
    simpa only [mem_insert_iff,mem_singleton_iff] using hS with rfl | rfl
  · obtain ⟨h₂,k₂,h₃,k₃⟩ := hMinus x y w hSlice s
    exact ⟨h₂.trans (le_max_left _ _),k₂.trans (le_max_left _ _),
      h₃.trans (le_max_left _ _),k₃.trans (le_max_left _ _)⟩
  · obtain ⟨h₂,k₂,h₃,k₃⟩ := hPlus x y w hSlice s
    exact ⟨h₂.trans (le_max_right _ _),k₂.trans (le_max_right _ _),
      h₃.trans (le_max_right _ _),k₃.trans (le_max_right _ _)⟩

end CriticalCollapse.NonColl
