module

public import CriticalCollapse.Proofs.Ria279.UniformRootSeven
public import CriticalCollapse.Proofs.Ria279.ClippedParametersEight
public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull CentreExt Ri211 Riabc272 NCData

private theorem solutionOnCentreTriangle {D : Set (ℝ × ℝ)} {a b Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hd : HasCenterData D F O r phi) (hab : a < b)
    (hsub : centreTriangle a b ⊆ D) :
    P52gData.TriangleClass Lambda a b F O r phi := by
  have hUD := uniqueDiffOn_centreTriangle hab
  have hsol := Model2.isDoubleNullSolution_mono hs hsub hUD
  have hc := R1fu287.hasCenterData_mono hs hd hsub hUD
  have hdiag (t : ℝ) (ht : t ∈ Icc a b) : (t,t) ∈ centreTriangle a b := ⟨ht.1,le_rfl,ht.2⟩
  exact ⟨hsol.2.2.1,hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1,
    hsol.2.2.2.2.2.1,hsol.2.2.2.2.2.2,
    fun t ht => (hc.1 _ (hdiag t ht)).2.mpr rfl,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).1,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).2.2.2.2.1,
    fun t ht => (hc.2 _ (hdiag t ht) rfl).2.1⟩

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2–5.3), intrinsic input
transfer at off-centre points with v ≤ u_epsilon. The entire past
centre triangle lies in the epsilon domain. The reference solution at
the shifted centre exponent comes from landed RR-63A-U, and landed
STRIP-UNIQ identifies its finite jets with the intrinsic jets there.
The same reference estimates also give the stated first-jet bounds,
with one coefficient fixed before the cone and epsilon. -/
theorem rieBC3_intrinsic_beforeCEps {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ C > 0, ∀ c : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ eps ∈ Ioc (0 : ℝ) (1/16),
    let a := Elem.uEps eps
    let d := cEps c eps
    let D := regionIEps uIn a c Lambda eps
    let E := regionK (d^2) (curveCoeffEps c Lambda eps) uIn
    ∃ O r phi : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda E O r phi) ∧
      HasCenterData E (phiCenterLog d) O r phi ∧
      ∀ {OE rE phiE : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 Lambda D OE rE phiE →
      HasCenterData D (phiCenterLog d) OE rE phiE →
      ∀ p ∈ D, p.1 < p.2 → p.2 ≤ a →
        (∀ j : ℕ, j ≤ 3 →
          iteratedFDerivWithin ℝ j OE D p = iteratedFDerivWithin ℝ j O E p ∧
          iteratedFDerivWithin ℝ j phiE D p = iteratedFDerivWithin ℝ j phi E p) ∧
        (∀ j : ℕ, j ≤ 4 →
          iteratedFDerivWithin ℝ j rE D p = iteratedFDerivWithin ℝ j r E p) ∧
        (1/4 ≤ partialV D rE p ∧ partialV D rE p ≤ 3/4) ∧
        |partialU D phiE p| ≤ C/|p.1| ∧
        |partialV D phiE p| ≤ C*|p.1*p.2|^(-(1:ℝ)/2) := by
  obtain ⟨_,_,C,hC,U,hU,hU1,H⟩ := Ria279.rr63aU hn hLambda
  refine ⟨U,⟨hU,hU1⟩,C,hC,?_⟩
  intro c hc uIn huIn eps heps a d D E
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hLambda hc heps.1.le heps.2
  have hG := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar
  have hd0 : d ≠ 0 := by
    have hh : (3/4 : ℝ) ≤ d^2 := hG.1
    intro h
    rw [h] at hh
    norm_num at hh
  have hK : 0 < curveCoeffEps c Lambda eps := hG.2.2
  have ha : a < 0 := Elem.uEps_neg heps.1
  have huCut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  obtain ⟨O,r,phi,hs,hd,_,_,_,_,_,_,HX,_⟩ :=
    H d (curveCoeffEps c Lambda eps) uIn hpar huIn.2 huCut
  refine ⟨O,r,phi,hs,hd,?_⟩
  intro OE rE phiE he hde p hp hpstrict hp_a
  let T := centreTriangle p.1 p.2
  have hUD : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle hpstrict
  have hDE : D ⊆ E := Ria279.r63b3srcClipped_epsRegion8 hd0 ha
  have hpE := hDE hp
  have hTE : T ⊆ E := riaEs_region_triangle (sq_nonneg d) hK hpE
  have hTD : T ⊆ D := by
    intro q hq
    have hqE := hTE hq
    have hqa : q.1 ≤ a := hq.2.1.trans (hq.2.2.trans hp_a)
    have hcurve : vCurveEps c Lambda eps q.1 =
        -(curveCoeffEps c Lambda eps*|q.1|^(d^2+2)) := by
      have hratio : alphaEps c eps / (cEps c eps)^2 = d^2+1 := by
        change cEps c eps ≠ 0 at hd0
        unfold alphaEps
        dsimp only [d]
        field_simp
      unfold vCurveEps curveCoeffEps
      rw [hratio,show 1+(d^2+1) = d^2+2 by ring]
      ring
    exact ⟨hqE.1,hqa,hqE.2.2.1,hcurve.symm ▸ hqE.2.2.2⟩
  have hpT : p ∈ T := ⟨le_rfl,hpstrict.le,le_rfl⟩
  have he2 : IsDoubleNullSolution 2 Lambda D OE rE phiE :=
    ⟨le_rfl,he.2.1,he.2.2.1.of_le (by norm_num),he.2.2.2.1.of_le (by norm_num),
      he.2.2.2.2.1.of_le (by norm_num),he.2.2.2.2.2⟩
  have hs2 : IsDoubleNullSolution 2 Lambda E O r phi := hs 2 le_rfl
  obtain ⟨hO,hr,hphi⟩ := P52gData.stripUniq_triangle hLambda hpstrict
    (solutionOnCentreTriangle he2 hde hpstrict hTD)
    (solutionOnCentreTriangle hs2 hd hpstrict hTE)
  have hjet {f g : ℝ × ℝ → ℝ} {j : ℕ} (hf : ContDiffOn ℝ j f D)
      (hg : ContDiffOn ℝ j g E) (hfg : EqOn f g T) :
      iteratedFDerivWithin ℝ j f D p = iteratedFDerivWithin ℝ j g E p := by
    rw [← iteratedFDerivWithin_subset hTD hUD he.2.1 hf hpT,
      ← iteratedFDerivWithin_subset hTE hUD hs2.2.1 hg hpT]
    exact iteratedFDerivWithin_congr hfg hpT j
  have hjv {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D)
      (hg : ContDiffOn ℝ 1 g E) (hfg : EqOn f g T) :
      partialV D f p = partialV E g p := by
    rw [← Model2.partialV_subset hTD hUD hpT (hf.differentiableOn (by norm_num) p hp),
      ← Model2.partialV_subset hTE hUD hpT (hg.differentiableOn (by norm_num) p hpE)]
    exact partialV_congr hfg hpT
  have hju {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D)
      (hg : ContDiffOn ℝ 1 g E) (hfg : EqOn f g T) :
      partialU D f p = partialU E g p := by
    rw [← Model2.partialU_subset hTD hUD hpT (hf.differentiableOn (by norm_num) p hp),
      ← Model2.partialU_subset hTE hUD hpT (hg.differentiableOn (by norm_num) p hpE)]
    exact partialU_congr hfg hpT
  have hs3 := hs 3 (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    exact ⟨hjet (he.2.2.1.of_le hle) (hs3.2.2.1.of_le hle) hO,
      hjet (he.2.2.2.2.1.of_le hle) (hs3.2.2.2.2.1.of_le hle) hphi⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    exact hjet (he.2.2.2.1.of_le hle) (hs3.2.2.2.1.of_le hle) hr
  · rw [hjv (he.2.2.2.1.of_le (by norm_num)) (hs3.2.2.2.1.of_le (by norm_num)) hr]
    exact ⟨(HX.1 p hpE).1.1,(HX.1 p hpE).1.2.1⟩
  · rw [hju (he.2.2.2.2.1.of_le (by norm_num)) (hs3.2.2.2.2.1.of_le (by norm_num)) hphi]
    exact (HX.2.1 p hpE).1
  · rw [hjv (he.2.2.2.2.1.of_le (by norm_num)) (hs3.2.2.2.2.1.of_le (by norm_num)) hphi]
    exact (HX.2.1 p hpE).2.1

end CriticalCollapse.RiEps
