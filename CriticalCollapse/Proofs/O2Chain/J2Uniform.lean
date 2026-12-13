module

public import CriticalCollapse.Proofs.O2Chain.J2Boundary
public import CriticalCollapse.Proofs.O2Chain.ExponentMargins

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-J2 (RR-O2 §3.1--3.4, O2-4 and O2-L2): uniform
boundary cancellation and summability, from the complete four-clause O2-BG-CE
conclusion and O2-RI-L1. The source solutions and matching-curve inclusion
are the existence context. The coefficient of the exponent loss is fixed
before eta; eta is fixed before the cone, epsilon, and integration endpoints.
No O2-ID quotient convention is needed for this proof. -/
theorem o2J2_uniform_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (c Λ K : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hK : 0 ≤ K) :
    ∃ η0 > 0, η0 ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 ∧
    ∀ η ∈ Ioc 0 η0,
    ∀ (D : ℝ → ℝ → Set (ℝ × ℝ))
      (Ω2 r φ Ω2e re φe : ℝ → ℝ → ℝ × ℝ → ℝ),
    (∃ uE > 0, ∃ εE > 0,
      ∀ uIn ∈ Ico (-uE) 0, ∀ ε ∈ Ioo 0 (min εE (Elem.eps1 uIn)),
        IsDoubleNullSolution 2 Λ (D uIn ε) (Ω2 uIn ε) (r uIn ε) (φ uIn ε) ∧
        IsDoubleNullSolution 2 Λ (D uIn ε) (Ω2e uIn ε) (re uIn ε) (φe uIn ε) ∧
        ∀ u ∈ Icc uIn (Elem.uEps ε),
          (u, vCurve ((1 - ε) * c) Λ u) ∈ D uIn ε ∧
          0 < partialV (D uIn ε) (re uIn ε) (u, vCurve ((1 - ε) * c) Λ u)) →
    (∃ uBG > 0, ∃ εBG > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-uBG) 0, ∀ ε ∈ Ioo 0 (min εBG (Elem.eps1 uIn)),
      ∀ u ∈ Icc uIn (Elem.uEps ε),
        let v := vCurve ((1 - ε) * c) Λ u
        let p : ℝ × ℝ := (u, v)
        let γ := Model2.renormLapse (D uIn ε) (Ω2 uIn ε) (r uIn ε)
        |partialV (D uIn ε) (fun q => Real.log (γ q)) p - c ^ 2 / (|v|)| ≤
          C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |v| ∧
        (C⁻¹ * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1))) ≤ γ p ∧
          γ p ≤ C * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1)))) ∧
        partialV (D uIn ε) (r uIn ε) p ∈ Icc (1 / 4) 1 ∧
        |r uIn ε p - |u| / 2| ≤ C * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2))) →
    (∃ uRI > 0, ∃ εRI > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-uRI) 0, ∀ ε ∈ Ioo 0 (min εRI (Elem.eps1 uIn)),
      ∀ u ∈ Icc uIn (Elem.uEps ε),
        let p : ℝ × ℝ := (u, vCurve ((1 - ε) * c) Λ u)
        |partialV (D uIn ε) (fun q =>
          Real.log (Model2.renormLapse (D uIn ε) (Ω2e uIn ε) (re uIn ε) q) -
          (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 *
            Real.log (Model2.renormLapse (D uIn ε) (Ω2 uIn ε) (r uIn ε) q))) p| ≤
          C * ε * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ)))) /
            |p.2|) →
    ∃ uO2 > 0, ∃ εO2 > 0, ∃ C > 0,
      0 < 2 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ))) ∧
      ∀ uIn ∈ Ico (-uO2) 0, ∀ ε ∈ Ioo 0 (min εO2 (Elem.eps1 uIn)),
      let J2e := boundaryJ2 (D uIn ε) (Ω2e uIn ε) (re uIn ε)
        ((1 - ε) * c) ((1 - ε) * c) Λ
      let J2bg := boundaryJ2 (D uIn ε) (Ω2 uIn ε) (r uIn ε)
        c ((1 - ε) * c) Λ
      (∀ u ∈ Icc uIn (Elem.uEps ε),
        let p : ℝ × ℝ := (u, vCurve ((1 - ε) * c) Λ u)
        let γ := Model2.renormLapse (D uIn ε) (Ω2 uIn ε) (r uIn ε)
        let γe := Model2.renormLapse (D uIn ε) (Ω2e uIn ε) (re uIn ε)
        (partialV (D uIn ε) (fun q => Real.log (γe q)) p -
            ((1 - ε) * c) ^ 2 / |p.2|) -
          (partialV (D uIn ε) (fun q => Real.log (γ q)) p - c ^ 2 / |p.2|) =
          partialV (D uIn ε) (fun q => Real.log (γe q) -
            (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))) p -
            ε * (2 - ε) *
              (partialV (D uIn ε) (fun q => Real.log (γ q)) p - c ^ 2 / |p.2|)) ∧
      (∀ u ∈ Icc uIn (Elem.uEps ε),
        |J2e u - J2bg u| ≤ C * ε *
          |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ))))) ∧
      (∀ a b : ℝ, uIn ≤ a → a ≤ b → b ≤ Elem.uEps ε →
        (∫ u in a..b, |J2e u - J2bg u|) ≤ C * ε *
          |a| ^ (2 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ))))) := by
  obtain ⟨η0, hη0, hηbound, hmargin⟩ := o2Mj_chooseExponentCutoff n hn c K hc
  refine ⟨η0, hη0, hηbound, ?_⟩
  intro η hη D Ω2 r φ Ω2e re φe hExistence hO2BgCe hO2RiL1
  obtain ⟨uE, huE, εE, hεE, hExists⟩ := hExistence
  obtain ⟨uBG, huBG, εBG, hεBG, CBG, hCBG, hBg⟩ := hO2BgCe
  obtain ⟨uRI, huRI, εRI, hεRI, CRI, hCRI, hRi⟩ := hO2RiL1
  let loss := K * (η / (40 * (n : ℝ)))
  let β := 2 - c ^ 2 * (c ^ 2 + 1) - loss
  have hgap := o2J2_positiveGap n hn c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hloss : 0 ≤ loss := mul_nonneg hK (div_nonneg hη.1.le (by positivity))
  have hβ : 0 < β := by
    have hm := (hmargin η hη).2
    dsimp only [β, loss]
    linarith [hgap.2.2]
  let Cbase := CBG + CRI
  let C := 9 * Cbase + 9 * Cbase / β
  have hCbase : 0 < Cbase := add_pos hCBG hCRI
  have hC : 0 < C := by dsimp [C]; positivity
  have hCpoint : 9 * Cbase ≤ C := by
    dsimp [C]
    linarith [div_nonneg (show 0 ≤ 9 * Cbase by positivity) hβ.le]
  have hCint : 9 * Cbase / β ≤ C := by dsimp [C]; linarith
  let U := min (min uE uBG) (min uRI (1 / 2))
  let E := min (min εE εBG) (min εRI (1 / 2))
  have hU : 0 < U := lt_min (lt_min huE huBG) (lt_min huRI (by norm_num))
  have hE : 0 < E := lt_min (lt_min hεE hεBG) (lt_min hεRI (by norm_num))
  refine ⟨U, hU, E, hE, C, hC, hβ, ?_⟩
  intro uIn huIn ε hε
  have hε0 : 0 ≤ ε := hε.1.le
  have huE' : uIn ∈ Ico (-uE) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans huIn.1, huIn.2⟩
  have huBG' : uIn ∈ Ico (-uBG) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))).trans huIn.1, huIn.2⟩
  have huRI' : uIn ∈ Ico (-uRI) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1, huIn.2⟩
  have hεsmall : ε < 1 / 2 :=
    ((hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hεcut : ε < Elem.eps1 uIn := hε.2.trans_le (min_le_right _ _)
  have hεE' : ε ∈ Ioo 0 (min εE (Elem.eps1 uIn)) :=
    ⟨hε.1, lt_min (((hε.2.trans_le (min_le_left _ _)).trans_le
      (min_le_left _ _)).trans_le (min_le_left _ _)) hεcut⟩
  have hεBG' : ε ∈ Ioo 0 (min εBG (Elem.eps1 uIn)) :=
    ⟨hε.1, lt_min (((hε.2.trans_le (min_le_left _ _)).trans_le
      (min_le_left _ _)).trans_le (min_le_right _ _)) hεcut⟩
  have hεRI' : ε ∈ Ioo 0 (min εRI (Elem.eps1 uIn)) :=
    ⟨hε.1, lt_min (((hε.2.trans_le (min_le_left _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_left _ _)) hεcut⟩
  have huIn1 : -1 < uIn := by
    have : U ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [huIn.1]
  have hbetween := (Elem.bn01_between_iff huIn.2 huIn1 hε.1).mpr hεcut
  obtain ⟨hSol, hSole, hcurve⟩ := hExists uIn huE' ε hεE'
  have hbg (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) := hBg uIn huBG' ε hεBG' u hu
  have hrv (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) :
      partialV (D uIn ε) (r uIn ε) (u, vCurve ((1 - ε) * c) Λ u) ≠ 0 := by
    have h := (hbg u hu).2.2.1.1
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) h)
  have hre (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) := (hcurve u hu).2.ne'
  have hbgBound (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) :
      |partialV (D uIn ε) (fun q => Real.log
          (Model2.renormLapse (D uIn ε) (Ω2 uIn ε) (r uIn ε) q))
          (u, vCurve ((1 - ε) * c) Λ u) - c ^ 2 / (|vCurve ((1 - ε) * c) Λ u|)| ≤
        Cbase * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |vCurve ((1 - ε) * c) Λ u| := by
    exact (hbg u hu).1.trans (by dsimp [Cbase]; gcongr; linarith)
  have hriBound (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) :
      |partialV (D uIn ε) (fun q =>
        Real.log (Model2.renormLapse (D uIn ε) (Ω2e uIn ε) (re uIn ε) q) -
          (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 *
            Real.log (Model2.renormLapse (D uIn ε) (Ω2 uIn ε) (r uIn ε) q)))
          (u, vCurve ((1 - ε) * c) Λ u)| ≤
        Cbase * ε * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1) - loss) /
          |vCurve ((1 - ε) * c) Λ u| := by
    exact (hRi uIn huRI' ε hεRI' u hu).trans (by dsimp [Cbase]; gcongr; linarith)
  have hu1 (u : ℝ) (hu : u ∈ Icc uIn (Elem.uEps ε)) : |u| ≤ 1 := by
    rw [abs_of_neg (hu.2.trans_lt hbetween.2)]
    linarith [hu.1]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact o2J2_bracket_of_solutions hSol hSole (hcurve u hu).1 (hrv u hu) (hre u hu) c ε
  · intro u hu
    exact (o2J2_boundaryPointwise hSol hSole c ε u Cbase loss hΛ
      (by linarith [hgap.1]) hgap.2.1.le hε.1.le (by linarith)
      (hu.2.trans_lt hbetween.2) (hu1 u hu) hCbase.le hloss
      (hcurve u hu).1 (hrv u hu) (hre u hu) (hbgBound u hu) (hriBound u hu)).trans
        (by gcongr)
  · intro a b hua hab hbu
    have hsub (u : ℝ) (hu : u ∈ Icc a b) : u ∈ Icc uIn (Elem.uEps ε) :=
      ⟨hua.trans hu.1, hu.2.trans hbu⟩
    exact (o2J2_boundaryIntegral hSol hSole c ε a b Cbase loss hΛ
      (by linarith [hgap.1]) hgap.2.1.le hε.1.le (by linarith) hab
      (hbu.trans_lt hbetween.2) (hu1 a (hsub a ⟨le_rfl, hab⟩))
      hCbase.le hloss hβ (fun u hu => (hcurve u (hsub u hu)).1)
      (fun u hu => hrv u (hsub u hu)) (fun u hu => hre u (hsub u hu))
      (fun u hu => hbgBound u (hsub u hu)) (fun u hu => hriBound u (hsub u hu))).trans
        (by gcongr)

end CriticalCollapse.O2Chain
