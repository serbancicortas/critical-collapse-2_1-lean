module

public import CriticalCollapse.Proofs.C3tr221.Trace
public import CriticalCollapse.Proofs.ReadyC178.NearCongr

@[expose] public section
namespace CriticalCollapse.C3tr221
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186 Abel
open Loc4Thm171 Loc4Inv163 C3xCont212
open _root_.CriticalCollapse.Inv
open _root_.CriticalCollapse.YClass
open scoped ENNReal

/-- Every `X ∈ U_J` lies in the GT-CT-14 ball `𝔅(𝐌)` (`X = Σ(F)` by LOC4-UC, as the ball only
depends on values on `Δ_J`), under the C3-X hypotheses. -/
theorem c3xAp_mem_ball {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ classUJ Λ F t₀ δ) :
    X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)) := by
  obtain ⟨X₀, hball, -, -, -, -, huniq, -⟩ :=
    C3x213.c3x_centreEstimate hΛ hα hα1 hδ hF hFH hwidth
  obtain ⟨h1, h2, h3⟩ := huniq X hX
  exact ReadyC178.gtCt14Ball_congr hball h1.symm h2.symm h3.symm

/-- Graph node C3X-AP: a priori form of C3-X. Under `Λ < 0`, `α ∈ (1/2,1)`,
`β = α-1/2`, `δ ≤ δ_{3X}` and centre trace `F ∈ C^{3,β}(J)`, EVERY `X ∈ U_J` (centre-normalised
`C²` RC solution on `Δ_J` with centre datum `F`) satisfies C3-X (a)-(c) with the same constants,
with no finiteness hypothesis on `X`: (a) `X ∈ C⁴×C³×C³(Δ_J)`; (b) `T₃(X) ≤ T₃*`, `‖φ‖_{X³_α} ≤
L₂+T₃*` and the radius/lapse top Hölder sum `≤ T₃*`; (c) `‖S[N]‖_{X³_α} ≤ C_SN δ^{1-β} ≤
C_SN δ^θ`; and `Z₂(X) ≤ Z₂*`. -/
theorem c3xAp_apriori {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ X ∈ classUJ Λ F t₀ δ,
      -- (a)
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
      -- (b)
      zThree α (deltaJ t₀ δ) X < ⊤ ∧
      topTripleNorm 3 (deltaJ t₀ δ) X + (zThree α (deltaJ t₀ δ) X).toReal ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
          (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      x3AlphaNorm α t₀ δ X.2.2 ≤
        bigL2 Λ (kappa2 t₀ δ F) +
          tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
            (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      fieldCombinedSemi 4 (α-1/2) α (deltaJ t₀ δ) X.1 +
          fieldCombinedSemi 3 (α-1/2) α (deltaJ t₀ δ) X.2.1 ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
          (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      -- (c)
      ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) (deltaJ t₀ δ) ∧
      zTop 3 α (deltaJ t₀ δ) (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) < ⊤ ∧
      x3AlphaNorm α t₀ δ (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) ≤
        cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2)) ∧
      cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2)) ≤
        cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^((1-α)/2) ∧
      -- Z₂
      zTwo α (deltaJ t₀ δ) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  intro X hX
  have hball := c3xAp_mem_ball hΛ hα hα1 hδ hF hFH hwidth hX
  obtain ⟨hr, hw, hp, hz3, hz2⟩ := C3xCont212.c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hX
  have htop := C3xCont212.c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hX
  obtain ⟨hs3, hsz, hsx⟩ := C3x213.c3x_scalarCorrection hΛ hα hα1 hδ hF hFH hwidth hball hX
  have hd1 : δ ≤ 1 := by
    unfold delta3X deltaH2 at hwidth
    exact hwidth.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hC0 : 0 ≤ cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F)
      (etaJ t₀ δ α 3 F) := by
    have hκ1 : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
    have hT0 : 0 ≤ tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
        (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) :=
      le_trans (add_nonneg (topTripleNorm_nonneg 3 _ X) ENNReal.toReal_nonneg) htop
    have hL : 0 ≤ bigL2 Λ (kappa2 t₀ δ F) := by dsimp [bigL2,bigM2]; positivity
    have hl : 0 ≤ smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) := by
      have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
      obtain ⟨h16,_,_⟩ := C3xH3_200.smallL3_bounds (Λ := Λ) hκ1 hα1 hη
      linarith
    dsimp only [cSN3]
    positivity
  have hθ : cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^(1-(α-1/2)) ≤
      cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^((1-α)/2) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    exact Real.rpow_le_rpow_of_exponent_ge hδ hd1 (by linarith)
  exact ⟨hr, hw, hp, hz3, htop,
    C3xCont212.c3x_scalarX3Bound hΛ hα hα1 hδ hF hFH hwidth X hX,
    C3xCont212.c3x_metricTopSemi hΛ hα hα1 hδ hF hFH hwidth X hX, hs3, hsz, hsx, hθ, hz2⟩

/-- Graph node C3-TR consumed in a priori form ( with C3X-AP, as used at
C3-MAIN-T step 3, L.438): for every `X ∈ U_J` (not only the constructed `Σ(F)`) under the C3-X
hypotheses, the cone trace `K := S[N](t₀,·)` lies in `Y^3_alpha([0,δ])` with
`‖K‖_{Y^3} ≤ 2 C_SN δ^{1-β}`. -/
theorem c3Tr_coneTrace_apriori {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ X ∈ classUJ Λ F t₀ δ,
      MemY3 α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ∧
      y3Norm α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ≤
        2 * (cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2))) := by
  intro X hX
  have hball := c3xAp_mem_ball hΛ hα hα1 hδ hF hFH hwidth hX
  obtain ⟨-, hY, hn⟩ := c3Tr_trace_of_ball hΛ hα hα1 hδ hF hFH hwidth hball hX
  exact ⟨hY, hn⟩

end CriticalCollapse.C3tr221
