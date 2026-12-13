module

public import CriticalCollapse.Proofs.Uc196.GgUcr
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.Gt05b.TriangleWave
public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.LocexLean.Constraints
public import CriticalCollapse.Proofs.LocRi191.Main
public import CriticalCollapse.Proofs.LocexU203.GgSmrNear

@[expose] public section

namespace CriticalCollapse.LocexU203

open Set Loc4 Model2 CentreExt GtCt14 Gt05b

/-- Paper L.736–741, L.807–818,: the paper-class
centre-normalised C² wave solution on the closed centre triangle.  Its fields
are Ω², r, φ in double-null coordinates; the conditions are exactly positive
Ω², the three wave equations, the C³/C²/C² regularity, the regular-centre
gauge, and common centre scalar data. -/
structure PaperCentreSolution (Λ a b : ℝ) (F : ℝ → ℝ) where
  lapse : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  scalar : ℝ × ℝ → ℝ
  wave : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) lapse radius scalar
  normalized : IsCenterNormalized (centreTriangle a b) radius
  data : Model2.HasCenterData (centreTriangle a b) lapse scalar F

/-- Graph node LOCEX-U: two paper-class C²
centre-normalised wave solutions with the same centre datum coincide on the
whole closed centre triangle, under the reviewed admissible-radius threshold. -/
theorem locexU {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδM : δ ≤ delta14 Mbar)
    (X Y : PaperCentreSolution Λ t₀ (t₀ + δ) F) :
    EqOn X.lapse Y.lapse (centreTriangle t₀ (t₀ + δ)) ∧
    EqOn X.radius Y.radius (centreTriangle t₀ (t₀ + δ)) ∧
    EqOn X.scalar Y.scalar (centreTriangle t₀ (t₀ + δ)) := by
  let D := centreTriangle t₀ (t₀ + δ)
  have hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := by
    have hdiag : ContDiffOn ℝ 2 (fun t => X.scalar (t,t)) (Icc t₀ (t₀ + δ)) := by
      have hmap : ContDiffOn ℝ 2 (fun t : ℝ => (t,t)) (Icc t₀ (t₀ + δ)) := by fun_prop
      exact X.wave.contDiffOn_φ.comp hmap (by
        intro t ht
        exact ⟨ht.1, le_rfl, ht.2⟩)
    have htrace : EqOn (fun t => X.scalar (t,t)) F (Icc t₀ (t₀ + δ)) := by
      intro t ht
      have htD : (t,t) ∈ D := by exact ⟨ht.1, le_rfl, ht.2⟩
      exact (X.data t htD).2.1
    exact hdiag.congr (fun t ht => (htrace ht).symm)
  have hclass (Z : PaperCentreSolution Λ t₀ (t₀ + δ) F) :
      (pullbackRhoT Z.radius, fun q => Real.log (pullbackRhoT Z.lapse q),
        pullbackRhoT Z.scalar) ∈ classUJ Λ F t₀ δ := by
    have hsys := Z.wave
    have hnorm := Z.normalized
    have hdata := Z.data
    have hpos := hsys.Ω2_pos
    have hregR : ContDiffOn ℝ 3 Z.radius D := hsys.contDiffOn_r
    have hregW : ContDiffOn ℝ 2 Z.lapse D := hsys.contDiffOn_Ω2
    have hregP : ContDiffOn ℝ 2 Z.scalar D := hsys.contDiffOn_φ
    have hdouble := LocexLean.localExistenceAtCenter_constraintsPropagationReduction_fromGauge
      (by linarith : t₀ < t₀ + δ) hsys hnorm hdata
    have hRho := localExistenceAtCenter_rhoTReformulation hΛ
      (by linarith : t₀ < t₀ + δ) hdouble.2.2 hnorm hdata
    have hRhoD : rhoTDomain D = deltaJ t₀ δ := by
      simpa only [D, add_sub_cancel_left] using Gt05b.gt05_rhoTDomain_centreTriangle t₀ (t₀ + δ)
    have hregRp := contDiffOn_pullbackRhoT hregR
    have hregWp := contDiffOn_pullbackRhoT hregW
    have hregPp := contDiffOn_pullbackRhoT hregP
    have hregOmega : ContDiffOn ℝ 2 (fun q => Real.log (pullbackRhoT Z.lapse q))
        (rhoTDomain D) := by
      apply hregWp.log
      intro q hq
      exact (hpos (rhoTInv q) hq).ne'
    rw [hRhoD] at hregRp hregOmega hregPp
    change ContDiffOn ℝ 3 (pullbackRhoT Z.radius) (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (fun q => Real.log (pullbackRhoT Z.lapse q)) (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (pullbackRhoT Z.scalar) (deltaJ t₀ δ) ∧ _
    refine ⟨hregRp, hregOmega, hregPp, ?_⟩
    have hDuniq : UniqueDiffOn ℝ D := hsys.uniqueDiffOn
    have hOcont : ContinuousOn Z.lapse D := hregW.continuousOn
    have hOzero : ∀ p ∈ D, 0 ≤ Z.lapse p := fun p hp => (hpos p hp).le
    have hzero : ∀ s ∈ Icc t₀ (t₀ + δ), Z.radius (s,s) = 0 := by
      intro s hs
      have hsD : (s,s) ∈ D := by simp [D, centreTriangle, hs.1, hs.2]
      have he := hnorm.1
      have hc : (s,s) ∈ D ∩ centerLine := ⟨hsD, rfl⟩
      have hmem : (s,s) ∈ {p | p ∈ D ∧ Z.radius p = 0} := by rw [he]; exact hc
      exact hmem.2
    have hcentreV : ∀ s ∈ Icc t₀ (t₀ + δ),
        partialV D Z.radius (s,s) = 1/2 := by
      intro s hs
      have hsD : (s,s) ∈ D := by simp [D, centreTriangle, hs.1, hs.2]
      exact hnorm.2 s hsD
    have hradPos := LocPos.locexPos (hregR.of_le (by norm_num)) (le_of_lt hΛ) hOcont hOzero
      (fun p hp => by exact (hsys.wave p hp).2.1) hzero hcentreV
    obtain ⟨hphiOff, hphiMul, hrEq, hwEq, hdataRho⟩ := hRho
    dsimp [classUJ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hqD : q ∈ deltaJ t₀ δ := hq.1
      have hqρ : 0 < q.1 := by
        have hne : q.1 ≠ 0 := by simpa [centreGamma] using hq.2
        exact lt_of_le_of_ne hqD.1 (Ne.symm hne)
      have hqp : rhoTInv q ∈ D := by
        rw [← mem_rhoTDomain_iff, hRhoD]
        exact hqD
      have hp := hradPos (rhoTInv q) hqp
      apply hp.2.2.2.2
      simp [rhoTInv]
      linarith
    · intro q hq
      have hqD : q ∈ rhoTDomain D := by rw [hRhoD]; exact hq.1
      have hqρ : 0 < q.1 := by
        have hne : q.1 ≠ 0 := by simpa [centreGamma] using hq.2
        exact lt_of_le_of_ne hq.1.1 (Ne.symm hne)
      obtain ⟨hnz, heq⟩ := hphiOff q hqD hqρ
      have hm := heq
      rw [hRhoD] at hm
      have hz : pullbackRhoT Z.radius q ≠ 0 := hnz
      field_simp [hz] at hm ⊢
      nlinarith [hm]
    · intro q hq
      have hqD : q ∈ rhoTDomain D := by rw [hRhoD]; exact hq
      have heq := hrEq q hqD
      rw [hRhoD] at heq
      have hpb : 0 < pullbackRhoT Z.lapse q := by
        simpa [pullbackRhoT] using hpos (rhoTInv q) hqD
      rw [← Real.exp_log hpb] at heq
      exact heq
    · intro q hq
      have hqD : q ∈ rhoTDomain D := by rw [hRhoD]; exact hq
      have heq := hwEq q hqD
      rw [hRhoD] at heq
      have hpb : 0 < pullbackRhoT Z.lapse q := by
        simpa [pullbackRhoT] using hpos (rhoTInv q) hqD
      rw [← Real.exp_log hpb] at heq
      exact heq
    · intro q hq
      have hqD : q ∈ rhoTDomain D := by rw [hRhoD]; exact hq.1
      have hq0 : q.1 = 0 := by simpa [centreGamma] using hq.2
      have hqe : q = (0,q.2) := by ext <;> simp [hq0]
      have htD : (0,q.2) ∈ rhoTDomain D := by rw [← hqe]; exact hqD
      have heq := hdataRho q.2 htD
      rw [hRhoD] at heq
      rw [hqe]
      simpa using heq
  obtain ⟨hExist, _⟩ := Uc196.ggUcr hΛ hδ hF Mbar hM hδM
  obtain ⟨_, hRest⟩ := hExist
  obtain ⟨_, _, _, hUniq⟩ := hRest
  have hX := hUniq (pullbackRhoT X.radius,
    fun q => Real.log (pullbackRhoT X.lapse q), pullbackRhoT X.scalar) (hclass X)
  have hY := hUniq (pullbackRhoT Y.radius,
    fun q => Real.log (pullbackRhoT Y.lapse q), pullbackRhoT Y.scalar) (hclass Y)
  have heqR : EqOn (pullbackRhoT X.radius) (pullbackRhoT Y.radius) (deltaJ t₀ δ) :=
    fun q hq => (hX.1 hq).trans (hY.1 hq).symm
  have heqW : EqOn (fun q => Real.log (pullbackRhoT X.lapse q))
      (fun q => Real.log (pullbackRhoT Y.lapse q)) (deltaJ t₀ δ) :=
    fun q hq => (hX.2.1 hq).trans (hY.2.1 hq).symm
  have heqP : EqOn (pullbackRhoT X.scalar) (pullbackRhoT Y.scalar) (deltaJ t₀ δ) :=
    fun q hq => (hX.2.2 hq).trans (hY.2.2 hq).symm
  have hRhoD : rhoTDomain (centreTriangle t₀ (t₀ + δ)) = deltaJ t₀ δ := by
    simpa only [add_sub_cancel_left] using
      Gt05b.gt05_rhoTDomain_centreTriangle t₀ (t₀ + δ)
  have hcoord : ∀ p ∈ D, rhoTMap p ∈ deltaJ t₀ δ := by
    intro p hp
    rw [← hRhoD, rhoTDomain_eq_image]
    exact ⟨p, hp, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro p hp
  · have h := heqW (hcoord p hp)
    have hx := X.wave.Ω2_pos p hp
    have hy := Y.wave.Ω2_pos p hp
    have hlog := congrArg Real.exp h
    simpa [pullbackRhoT, rhoTInv_rhoTMap, Real.exp_log hx, Real.exp_log hy] using hlog
  · have h := heqR (hcoord p hp)
    simpa [pullbackRhoT, rhoTInv_rhoTMap] using h
  · have h := heqP (hcoord p hp)
    simpa [pullbackRhoT, rhoTInv_rhoTMap] using h

end CriticalCollapse.LocexU203
