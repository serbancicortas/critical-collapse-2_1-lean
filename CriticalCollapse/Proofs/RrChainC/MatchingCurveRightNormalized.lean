module

public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2 and (3.2)). The normalized
moving-fibre jets have right limits governed by the anomaly derivatives
on the fixed right interval. This applies even when the moving interval
has zero length at the limit. -/
theorem rrF1T2_rightNormalizedTrace {ι : Type*} {l : Filter ι}
    {a b : ℝ} {V : ι → ℝ} {H F : ℝ → ℝ} {L : ι → ℝ → ℝ} {d₁ d₂ d₃ : ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (Real.exp (H x)) (Icc a b) x)
    (hV : Tendsto V l (𝓝[Icc a b] a))
    (hf : ∀ᶠ u in l, V u ∈ Ioc a b ∧ ContDiffOn ℝ 3 (L u) (Icc a (V u))) :
    let J := fun u => Icc a (V u)
    let K := fun u => Icc (F a) (F (V u))
    let G := fun u => L u ∘ Function.invFunOn F (J u)
    let h₁ := derivWithin H (Icc a b) a
    let h₂ := iteratedDerivWithin 2 H (Icc a b) a
    Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) →
    Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) →
    Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) →
    Tendsto (fun u => derivWithin (G u) (K u) (F (V u))) l
      (𝓝 (Real.exp (-H a)*d₁)) ∧
    Tendsto (fun u => iteratedDerivWithin 2 (G u) (K u) (F (V u))) l
      (𝓝 (Real.exp (-2*H a)*(d₂-h₁*d₁))) ∧
    Tendsto (fun u => iteratedDerivWithin 3 (G u) (K u) (F (V u))) l
      (𝓝 (Real.exp (-3*H a)*(d₃-3*h₁*d₂+(2*h₁^2-h₂)*d₁))) := by
  intro J K G h₁ h₂ hd₁ hd₂ hd₃
  let I := Icc a b
  have ha : a ∈ I := ⟨le_rfl,hab.le⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have h₀ := (hH.continuousOn a ha).tendsto.comp hV
  have t₁ := ((hH.derivWithin (m := 1) hI (by norm_num)).continuousOn
    a ha).tendsto.comp hV
  have t₂ := ((hH.continuousOn_iteratedDerivWithin (by norm_num : (2 : WithTop ℕ∞) ≤ 2)
    hI) a ha).tendsto.comp hV
  have first := h₀.neg.exp.mul hd₁
  have second := (h₀.const_mul (-2)).exp.mul (hd₂.sub (t₁.mul hd₁))
  have third := (h₀.const_mul (-3)).exp.mul
    ((hd₃.sub ((t₁.const_mul 3).mul hd₂)).add ((((t₁.pow 2).const_mul 2).sub t₂).mul hd₁))
  have eqs (u : ι) (hu : V u ∈ Ioc a b) (hL : ContDiffOn ℝ 3 (L u) (J u)) :
      let H₁ := derivWithin H I (V u)
      let H₂ := iteratedDerivWithin 2 H I (V u)
      let L₁ := derivWithin (L u) (J u) (V u)
      let L₂ := iteratedDerivWithin 2 (L u) (J u) (V u)
      let L₃ := iteratedDerivWithin 3 (L u) (J u) (V u)
      derivWithin (G u) (K u) (F (V u)) = Real.exp (-H (V u))*L₁ ∧
      iteratedDerivWithin 2 (G u) (K u) (F (V u)) = Real.exp (-2*H (V u))*(L₂-H₁*L₁) ∧
      iteratedDerivWithin 3 (G u) (K u) (F (V u)) =
        Real.exp (-3*H (V u))*(L₃-3*H₁*L₂+(2*H₁^2-H₂)*L₁) := by
    intro H₁ H₂ L₁ L₂ L₃
    have sub : J u ⊆ I := Icc_subset_Icc_right hu.2
    have hJ : UniqueDiffOn ℝ (J u) := uniqueDiffOn_Icc hu.1
    have hx : V u ∈ J u := ⟨hu.1.le,le_rfl⟩
    have h₁' : derivWithin H (J u) (V u) = H₁ :=
      derivWithin_subset sub (hJ _ hx) (hH.differentiableOn (by norm_num) _ (sub hx))
    have h₂' : iteratedDerivWithin 2 H (J u) (V u) = H₂ := by
      simp only [H₂,iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset sub hJ hI hH hx]
    have hH' := hH.mono sub
    have hF' y (hy : y ∈ J u) := (hF y (sub hy)).mono sub
    obtain ⟨hFirst,hSecond,_⟩ := rrF1T2_normalizedJetPullback hu.1 hx hH' hF' hL
    have hThird := (rrF1ChDef_subintervalThird hu.1 hH' hF' hL hx).2
    have he : iteratedDerivWithin 2 (L u) (J u) (V u) =
        derivWithin (derivWithin (L u) (J u)) (J u) (V u) := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    refine ⟨hFirst, hSecond.trans ?_, ?_⟩
    · rw [rrF1ChDef_second hJ (hH'.of_le (by norm_num)) (hL.of_le (by norm_num)) hx,
        ← he, h₁']
    · rw [hThird,h₁',h₂']
  simp only [← Real.exp_eq_exp_ℝ] at first second third
  refine ⟨first.congr' ?_,second.congr' ?_,third.congr' ?_⟩
  · exact hf.mono fun u hu => (eqs u hu.1 hu.2).1.symm
  · exact hf.mono fun u hu => (eqs u hu.1 hu.2).2.1.symm
  · exact hf.mono fun u hu => (eqs u hu.1 hu.2).2.2.symm

end CriticalCollapse.RrChainC
