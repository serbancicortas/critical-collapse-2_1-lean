module

public import CriticalCollapse.Proofs.RiEps.GammaLogHigherWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Steps 3–4): retain the
logarithm in the first-u gamma difference. This estimate precedes the
second-u logarithmic difference, so no second-order difference input is
used. The constant precedes both fields and every variable scale. -/
theorem gammaDifference_firstU_logarithmic (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
      {p : ℝ × ℝ}, UniqueDiffWithinAt ℝ D p →
      DifferentiableWithinAt ℝ g D p → DifferentiableWithinAt ℝ ge D p →
      0 < g p → 0 < ge p → ∀ {U w X eps : ℝ},
      0 < U → 0 ≤ w → 1 ≤ X → 0 ≤ eps →
      let Xi := fun q => Real.log (ge q)-Real.log (g q)
      |g p| ≤ B*w → |partialU D g p| ≤ B*w/U →
      Real.exp (Xi p) ≤ B → |Real.exp (Xi p)-1| ≤ B*eps*(1+Real.log X) →
      |partialU D Xi p| ≤ B*eps/U →
      |partialU D (fun q => ge q-g q) p| ≤ C*eps*w/U*(1+Real.log X) := by
  let C := 1+B^2+B^3
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D g ge p hD dg de hg he U w X eps hU hw hX heps Xi hg0 hgu hex hem hxu
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hL0 : 0 ≤ 1+Real.log X := by linarith only [hL]
  have hex' : |Real.exp (Xi p)| ≤ B := by rwa [abs_of_pos (Real.exp_pos _)]
  rw [gamma_log_conversion_partialU hD dg de hg he]
  calc
    _ ≤ |partialU D g p| *|Real.exp (Xi p)-1|+
        |g p| *|Real.exp (Xi p)| *|partialU D Xi p| := by
      simpa only [abs_mul] using abs_add_le
        (partialU D g p*(Real.exp (Xi p)-1)) (g p*Real.exp (Xi p)*partialU D Xi p)
    _ ≤ (B*w/U)*(B*eps*(1+Real.log X))+(B*w)*B*(B*eps/U) := by gcongr
    _ = B^2*eps*w/U*(1+Real.log X)+B^3*eps*w/U := by ring
    _ ≤ B^2*eps*w/U*(1+Real.log X)+B^3*eps*w/U*(1+Real.log X) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hL)
    _ = (B^2+B^3)*eps*w/U*(1+Real.log X) := by ring
    _ ≤ C*eps*w/U*(1+Real.log X) := by
      gcongr
      dsimp [C]
      linarith only []

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3): simultaneous completion
of all three D-gamma-u rows from the primitive solution equations and
the lower difference/source rows. Xi_u, Xi_uv and Xi_uu are derived,
including the improved first-u gamma estimate needed in Xi_uu. This
component does not replace the complete graph supplier contracts. -/
theorem gammaDifference_threeU_from_lowerRows (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      D ⊆ closure (interior D) →
      (∀ q ∈ D, 0 < partialV D r q) → (∀ q ∈ D, 0 < partialV D rE q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s eps theta : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X →
      0 ≤ eps → eps ≤ 1 → 0 < theta → theta ≤ 1 →
      0 ≤ r p → r p ≤ U → |rE p| ≤ 3*r p → |Lambda/2| ≤ B →
      r p*U*X^s*(1+Real.log X) ≤ B → U^2*X^s ≤ B →
      U*V*X^s ≤ B → (r p)^2*X^s ≤ B →
      let G := fun q => O q/partialV D r q
      let GE := fun q => OE q/partialV D rE q
      let Xi := fun q => Real.log (GE q)-Real.log (G q)
      let DL := fun q => Real.log (OE q)-Real.log (O q)
      |partialU D DL p| ≤ B*eps/U →
      |partialU D (partialV D DL) p| ≤ B*(eps/theta)/(U*V)*X^theta →
      |partialU D (partialU D DL) p| ≤ B*eps/U^2*((theta⁻¹)^2*X^theta) →
      |G p| ≤ B*X^s → |partialU D G p| ≤ B*X^s/U →
      |partialV D G p| ≤ B*X^s/V →
      |partialU D (partialV D G) p| ≤ B*X^s/(U*V) →
      |partialU D (partialU D G) p| ≤ B*X^s/U^2*(1+Real.log X) →
      Real.exp (Xi p) ≤ B → |Real.exp (Xi p)-1| ≤ B*eps*(1+Real.log X) →
      |partialV D Xi p| ≤ B*eps/V →
      |GE p-G p| ≤ B*eps*X^s*(1+Real.log X) →
      |GE p-G p| ≤ B*(eps/theta)*X^s*X^(4*theta) →
      |partialV D GE p-partialV D G p| ≤ B*(eps/theta)*X^s/V*X^(4*theta) →
      |partialU D rE p| ≤ B → |partialV D rE p| ≤ B →
      |rE p-r p| ≤ B*eps*(r p)^2*U →
      |partialU D rE p-partialU D r p| ≤ B*eps*r p*U →
      |partialV D rE p-partialV D r p| ≤ B*eps*(r p)^2*X^s*X^theta →
      |partialU D (fun q => GE q-G q) p| ≤ C*eps*theta⁻¹/U*X^(s+4*theta) ∧
      |partialU D (partialV D (fun q => GE q-G q)) p| ≤
        C*eps*(theta⁻¹)^2/(U*V)*X^(s+4*theta) ∧
      |partialU D (partialU D (fun q => GE q-G q)) p| ≤
        C*eps*(theta⁻¹)^2/U^2*X^(s+4*theta) := by
  obtain ⟨Cu,hCu,Hu⟩ := gammaDifference_logU_weighted B hB
  obtain ⟨Cm,hCm,Hm⟩ := gammaDifference_logMixed_weighted B hB
  let B1 := 1+B+Cu+Cm
  have hB1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hBB1 : B ≤ B1 := by dsimp [B1]; linarith only [hCu,hCm]
  have hCu1 : Cu ≤ B1 := by dsimp [B1]; linarith only [hB,hCm]
  have hCm1 : Cm ≤ B1 := by dsimp [B1]; linarith only [hB,hCu]
  obtain ⟨Cf,hCf,Hf⟩ := gammaDifference_firstU_logarithmic B1 hB1
  let B2 := B1+Cf
  have hB2 : 0 ≤ B2 := by dsimp [B2]; positivity
  have h12 : B1 ≤ B2 := by dsimp [B2]; linarith only [hCf]
  have hBB2 : B ≤ B2 := hBB1.trans h12
  have hCf2 : Cf ≤ B2 := by dsimp [B2]; linarith only [hB1]
  obtain ⟨Cs,hCs,Hs⟩ := gammaDifference_logSecondU_weighted B2 hB2
  let B3 := B2+Cs
  have hB3 : 0 ≤ B3 := by dsimp [B3]; positivity
  have h23 : B2 ≤ B3 := by dsimp [B3]; linarith only [hCs]
  have hBB3 : B ≤ B3 := hBB2.trans h23
  have hCu3 : Cu ≤ B3 := hCu1.trans (h12.trans h23)
  have hCm3 : Cm ≤ B3 := hCm1.trans (h12.trans h23)
  have hCs3 : Cs ≤ B3 := by dsimp [B3]; linarith only [hB2]
  obtain ⟨C,hC,H⟩ := gammaDifference_u_of_logJets B3 hB3
  refine ⟨C,hC,?_⟩
  intro D Lambda O r phi OE rE phiE hs he hclosure hP hPE p hp
    U V X s eps theta hU hU1 hV hX heps heps1 ht ht1 hr hrU hrE hl
    hlogscale hscaleU hscaleV hscaleR G GE Xi DL
    hDL hDLuv hDLuu hG hGu hGv hGuv hGuu hex hem hxv hDGlog hDG hDGv
    hQE hPEp hDR hDQ hDP
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hw : 0 ≤ X^s := Real.rpow_nonneg hX0.le s
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hL0 : 0 ≤ 1+Real.log X := by linarith only [hL]
  have hscale : r p*U*X^s ≤ B :=
    (le_mul_of_one_le_right (by positivity) hL).trans hlogscale
  have hG3 : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGE3 : ContDiffOn ℝ 3 GE D := he.2.2.1.div
    (contDiffOn_partialV (n := 3) he.2.2.2.1 he.2.1) (fun q hq => (hPE q hq).ne')
  have hgpos : ∀ q ∈ D, 0 < G q :=
    fun q hq => div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)
  have hepos : ∀ q ∈ D, 0 < GE q :=
    fun q hq => div_pos (he.2.2.2.2.2.1 q hq) (hPE q hq)
  have hxu : |partialU D Xi p| ≤ Cu*eps/U :=
    Hu hs he hP hPE hp hU hU1 hw heps hrE hl hDL hG hDGlog hDR hlogscale hscaleR
  have hDGu : |partialU D (fun q => GE q-G q) p| ≤ Cf*eps*X^s/U*(1+Real.log X) := by
    apply Hf (hs.2.1 p hp) (hG3.differentiableOn (by norm_num) p hp)
      (hGE3.differentiableOn (by norm_num) p hp) (hgpos p hp) (hepos p hp)
      hU hw hX heps
    · exact hG.trans (by gcongr)
    · exact hGu.trans (by gcongr)
    · exact hex.trans hBB1
    · exact hem.trans (by gcongr)
    · exact hxu.trans (by gcongr)
  have hxuv : |partialU D (partialV D Xi) p| ≤ Cm*eps*theta⁻¹/(U*V)*X^(4*theta) :=
    Hm hs he hclosure hP hPE hp hU hU1 hV hX heps ht ht1 hrE hl
      hscale hscaleV hscaleR hDLuv hDGv hDG hPEp hGv hG hDR hDP
  have hDGu' : |partialU D GE p-partialU D G p| ≤ B2*eps*X^s/U*(1+Real.log X) := by
    rw [← partialU_sub (hs.2.1 p hp)
      (hGE3.differentiableOn (by norm_num) p hp) (hG3.differentiableOn (by norm_num) p hp)]
    exact hDGu.trans (by gcongr)
  have hxuu : |partialU D (partialU D Xi) p| ≤ Cs*eps*(theta⁻¹)^2/U^2*X^theta := by
    apply Hs hs he hclosure hP hPE hp hU hU1 hX heps ht ht1 hr hrU hrE
      (hl.trans hBB2) (hscaleU.trans hBB2)
    · exact hDLuu.trans (by gcongr)
    · exact hDGu'
    · exact hDGlog.trans (by gcongr)
    · exact hQE.trans hBB2
    · exact hGu.trans (by gcongr)
    · exact hG.trans (by gcongr)
    · exact hDR.trans (by gcongr)
    · exact hDQ.trans (by gcongr)
  apply H hs.2.1 (hG3.of_le (by norm_num)) (hGE3.of_le (by norm_num))
    hgpos hepos hp hU hV hX heps heps1 ht ht1
  · exact hG.trans (by gcongr)
  · exact hGu.trans (by gcongr)
  · exact hGv.trans (by gcongr)
  · exact hGuv.trans (by gcongr)
  · exact hGuu.trans (by gcongr)
  · exact hex.trans hBB3
  · exact hem.trans (by gcongr)
  · exact hxu.trans (by gcongr)
  · exact hxv.trans (by gcongr)
  · exact hxuv.trans (by gcongr)
  · exact hxuu.trans (by gcongr)

end CriticalCollapse.RiEps
