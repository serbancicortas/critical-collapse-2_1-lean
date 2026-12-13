module

public import CriticalCollapse.Proofs.NonColl.SeamSweptPasting
public import CriticalCollapse.Proofs.NonColl.SeamRadiusRegularity
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC Ode4
open scoped Topology

private theorem firstStripClassicalField
    {c Λ uIn ε l h : ℝ} {f F P Q : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hlv : l < uEps ε)
    (hvh : uEps ε < h) (hhi : h < epsilonSeam c Λ ε) :
    let B := firstStrip c Λ uIn ε
    let D := B ∩ Prod.snd ⁻¹' Icc l h
    let S := B ∩ Prod.snd ⁻¹' Ioo l (uEps ε)
    let T := B ∩ Prod.snd ⁻¹' Ioo (uEps ε) h
    ContDiffOn ℝ 2 f D → ContDiffOn ℝ 1 F D →
    EqOn (partialU D (partialV D f)) F D →
    ContinuousOn P D → ContinuousOn Q D →
    (∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
      ContDiffOn ℝ 3 f A ∧ EqOn ((partialU A)^[3] f) P A ∧
        EqOn ((partialV A)^[3] f) Q A) →
    ContDiffOn ℝ 3 f D := by
  intro B D S T hf hF heq hP hQ hside
  have hgeo (W : Set ℝ) (hW : W ⊆ Icc l h) (hUni : UniqueDiffOn ℝ W)
      (hCl : W ⊆ closure (interior W)) :=
    seamC3S1_firstStripBandCalculus hΛ hc hε hIn hlo hhi hW hUni hCl
  have hD := (hgeo (Icc l h) Subset.rfl (uniqueDiffOn_Icc (hlv.trans hvh))
    (by rw [interior_Icc, closure_Ioo (hlv.trans hvh).ne])).1
  have hsideGeo (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) :
      A ⊆ D ∧ UniqueDiffOn ℝ A ∧ A ⊆ closure (interior A) := by
    have hg (W : Set ℝ) (hw : W ⊆ Icc l h) (hop : IsOpen W) :
        B ∩ Prod.snd ⁻¹' W ⊆ D ∧ UniqueDiffOn ℝ (B ∩ Prod.snd ⁻¹' W) ∧
          B ∩ Prod.snd ⁻¹' W ⊆ closure (interior (B ∩ Prod.snd ⁻¹' W)) :=
      ⟨fun _ hp => ⟨hp.1, hw hp.2⟩, hgeo W hw hop.uniqueDiffOn
        (by rw [hop.interior_eq]; exact subset_closure)⟩
    rcases hA with rfl | rfl
    · exact hg _ (fun _ hp => ⟨hp.1.le, (hp.2.trans hvh).le⟩) isOpen_Ioo
    · exact hg _ (fun _ hp => ⟨(hlv.trans hp.1).le, hp.2.le⟩) isOpen_Ioo
  let G : ℕ → ℕ → ℝ × ℝ → ℝ
    | 3, 0 => P
    | 0, 3 => Q
    | 2, 1 => partialU D F
    | 1, 2 => partialV D F
    | i, j => (partialU D)^[i] ((partialV D)^[j] f)
  refine seamC3S1_firstStripBandOfMixedRepresentatives hΛ hc hε hIn hlo hlv hvh hhi
    (fun A hA => (hside A hA).1) G (by intro q hq; rfl) ?_
  have hlow (i j : ℕ) (hij : i + j ≤ 2) :
      ContinuousOn ((partialU D)^[i] ((partialV D)^[j] f)) D ∧
        ∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
          EqOn ((partialU D)^[i] ((partialV D)^[j] f))
            ((partialU A)^[i] ((partialV A)^[j] f)) A := by
    have hfij : ContDiffOn ℝ (i + j : ℕ) f D := hf.of_le (by exact_mod_cast hij)
    have hV := Calc.contDiffOn_iterate_partialV hD j i hfij
    refine ⟨(GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa using hV)).continuousOn, ?_⟩
    intro A hA q hq
    obtain ⟨hAD, hUA, _⟩ := hsideGeo A hA
    exact (mainNoncollapsing_mixedJetRestrict hAD hUA hD i j hfij hq).symm
  have hmixed (i j : ℕ) (hij : i + j ≤ 1) :
      ContinuousOn ((partialU D)^[i] ((partialV D)^[j] F)) D ∧
        ∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
          EqOn ((partialU D)^[i] ((partialV D)^[j] F))
            ((partialU A)^[i+1] ((partialV A)^[j+1] f)) A := by
    have hFij : ContDiffOn ℝ (i + j : ℕ) F D := hF.of_le (by exact_mod_cast hij)
    have hV := Calc.contDiffOn_iterate_partialV hD j i hFij
    refine ⟨(GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa using hV)).continuousOn, ?_⟩
    intro A hA
    obtain ⟨hAD, hUA, hCl⟩ := hsideGeo A hA
    have hEqA : EqOn (partialU A (partialV A f)) F A := by
      intro q hq
      exact (mainNoncollapsing_mixedJetRestrict hAD hUA hD 1 1
        (by simpa using hf) hq).trans (heq (hAD hq))
    have hrel := GGGou2.formal_mixed_relation hUA hCl
      (k := 3) (a := i) (b := j) (hside A hA).1 (by omega) hEqA
    intro q hq
    exact (mainNoncollapsing_mixedJetRestrict hAD hUA hD i j hFij hq).symm.trans
      (hrel hq).symm
  intro i j hij
  have hij' : i + j ≤ (3 : ℕ) := hij
  have hi : i ≤ 3 := (Nat.le_add_right i j).trans hij'
  have hj : j ≤ 3 := (Nat.le_add_left j i).trans hij'
  interval_cases i <;> interval_cases j <;> norm_num at hij'
  all_goals first
    | exact ⟨hP, fun A hA q hq => ((hside A hA).2.1 hq).symm⟩
    | exact ⟨hQ, fun A hA q hq => ((hside A hA).2.2 hq).symm⟩
    | simpa [G] using hmixed 1 0 (by decide)
    | simpa [G] using hmixed 0 1 (by decide)
    | exact hlow _ _ (by decide)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, whole-band pasting).
Common continuous pure cubic representatives suffice for a classical
solution on a closed physical first-strip band. The wave equations
supply the mixed representatives, and Raychaudhuri supplies the radius
upgrade. All side jets converge to the within-band jets. -/
theorem seamC3S1_classicalFirstStripBandOfPureCubicRepresentatives
    {c Λ uIn ε l h : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hlv : l < uEps ε)
    (hvh : uEps ε < h) (hhi : h < epsilonSeam c Λ ε) :
    let B := firstStrip c Λ uIn ε
    let D := B ∩ Prod.snd ⁻¹' Icc l h
    let S := B ∩ Prod.snd ⁻¹' Ioo l (uEps ε)
    let T := B ∩ Prod.snd ⁻¹' Ioo (uEps ε) h
    let L := fun q => Real.log (Ω q)
    IsDoubleNullSolution 2 Λ D Ω r φ → (∀ q ∈ D, 0 < r q) →
    (∀ f ∈ ({φ,L} : Set ((ℝ × ℝ) → ℝ)),
      ∃ P Q : ℝ × ℝ → ℝ, ContinuousOn P D ∧ ContinuousOn Q D ∧
        ∀ A : Set (ℝ × ℝ), A = S ∨ A = T →
          ContDiffOn ℝ 3 f A ∧ EqOn ((partialU A)^[3] f) P A ∧
            EqOn ((partialV A)^[3] f) Q A) →
    IsDoubleNullSolution 3 Λ D Ω r φ ∧
      ∀ A ⊆ D, UniqueDiffOn ℝ A → ∀ p ∈ D,
        (∀ i j : ℕ, i + j ≤ 3 →
          Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU D)^[i] ((partialV D)^[j] φ)) p)) ∧
          Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU D)^[i] ((partialV D)^[j] L)) p))) ∧
        (∀ i j : ℕ, i + j ≤ 4 →
          Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU D)^[i] ((partialV D)^[j] r)) p))) := by
  intro B D S T L hsol hr hPure
  have hparts := hsol
  obtain ⟨_, hD, hΩ, hr₃, hφ, hΩpos, heqs⟩ := hparts
  have hr₂ : ContDiffOn ℝ 2 r D := hr₃.of_le (by norm_num)
  have hL := hΩ.log (fun q hq => (hΩpos q hq).ne')
  have hA := DoubleNull.contDiffOn_partialU (n := 1) hr₂ hD
  have hB := DoubleNull.contDiffOn_partialV (n := 1) hr₂ hD
  have hP := DoubleNull.contDiffOn_partialU (n := 1) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 1) hφ hD
  have hF : ContDiffOn ℝ 1 (bn08PhiSource D r φ) D :=
    ((hA.mul hQ).add (hB.mul hP)).neg.div (contDiffOn_const.mul (hr₂.of_le (by norm_num)))
      (fun q hq => mul_ne_zero (by norm_num) (hr q hq).ne')
  have hG : ContDiffOn ℝ 1 (bn08LogSource Λ D Ω φ) D :=
    (hP.neg.mul hQ).add ((contDiffOn_const.mul (hΩ.of_le (by norm_num))).div_const 2)
  have hFEq : EqOn (partialU D (partialV D φ)) (bn08PhiSource D r φ) D := by
    intro q hq
    dsimp [bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hr q hq).ne')).mpr
    linear_combination (heqs q hq).1
  have hGEq : EqOn (partialU D (partialV D L)) (bn08LogSource Λ D Ω φ) D := by
    intro q hq
    dsimp [L, bn08LogSource]
    linarith [(heqs q hq).2.2.1]
  obtain ⟨Pφ, Qφ, hPφ, hQφ, hφside⟩ := hPure φ (by simp)
  obtain ⟨PL, QL, hPL, hQL, hLside⟩ := hPure L (by simp)
  have hφ3 := firstStripClassicalField hΛ hc hε hIn hlo hlv hvh hhi hφ hF hFEq hPφ hQφ hφside
  have hL3 := firstStripClassicalField hΛ hc hε hIn hlo hlv hvh hhi hL hG hGEq hPL hQL hLside
  have hcl := (seamC3S1_firstStripBandCalculus hΛ hc hε hIn hlo hhi
    (W := Icc l h) Subset.rfl (uniqueDiffOn_Icc (hlv.trans hvh))
    (by rw [interior_Icc, closure_Ioo (hlv.trans hvh).ne])).2
  exact seam_classicalSolutionAndTraces hsol hcl hL3 hφ3

end CriticalCollapse.NonColl
