module

public import CriticalCollapse.Proofs.P66ExtB.JacobianContract

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph nodes P66-TRANS and P66-CORNER (P66-CLOSE §§2.2,4.2):
the actual prescribed scalar, log-lapse and radius data are classical
C3/C3/C4 on the entire renormalized outgoing interval across zero.
The full background inputs of the constructed Jacobian are retained.
This establishes the common smooth datum before an exterior epsilon
solution is constructed. No exterior epsilon solution is a premise. -/
theorem prescribedData_across_zero {CE κ q α Uκ : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hUκ : 0 < Uκ) :
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0) →
    (∀ ε ∈ Ioo 0 ε₀, IsDoubleNullSolution 3 Λ (N ε) Ω r φ) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ N ε, 0 < partialV (N ε) r p) →
    ∀ (_hP51E3Lambda0 : ∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∀ (_hB0Extpos : ∀ a₁ ∈ I, |a₁| ≤ Uκ →
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q, κ/4*|p.1|^(q+2) ≤ partialV Q r p ∧
        0 < partialV Q r p),
    ∀ (_hJetMatching : ∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (Elem.uEps ε),
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV (N ε))^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV (N ε))^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV (N ε))^[j] r) (u,0))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let b := Elem.uEps ε
      let S := Icc (vneg ε) V₀
      let γ := fun v => Ω (b,v) / derivWithin (fun v => r (b,v)) S v
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
      let T := Icc (F (vneg ε)) (F V₀)
      let V := Function.invFunOn F S
      let shift := -ε*q*(2-ε)*Real.log |b|
      let dφ := fun w => (1-ε)*φ (b,V w)
      let dω := fun w => shift+Real.log (Ω (b,V w))
      let dr := fun w => r (b,V w)
      b ∈ I ∧ ε < ε₀ ∧ F (vneg ε) < 0 ∧ 0 < F V₀ ∧ V 0 = 0 ∧
      MapsTo V T S ∧
      ContDiffOn ℝ 3 dφ T ∧ ContDiffOn ℝ 3 dω T ∧ ContDiffOn ℝ 4 dr T := by
  dsimp only
  intro a V₀ ε₀ Λ ha hV₀ hε₀ Ω r φ vneg hPos hvnegAll hNegAll hNegSlope hP51 hB0 hMatchAll
  obtain ⟨δ,hδ,hJac⟩ := p66Jac_of_inputs hCE hκ hq hq1 hUκ
    a V₀ ε₀ Λ ha hV₀ hε₀ Ω r φ vneg hPos hvnegAll hNegAll hNegSlope hP51 hB0 hMatchAll
  refine ⟨δ,hδ,?_⟩
  intro ε he
  obtain ⟨hbI,he0,hF0,hEnds,hImage,hF,hV,hLeft,hRight,_,hWl,_,hr,_,_⟩ := hJac ε he
  let b := Elem.uEps ε
  let S := Icc (vneg ε) V₀
  let γ := fun v => Ω (b,v)/derivWithin (fun v => r (b,v)) S v
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
  let T := Icc (F (vneg ε)) (F V₀)
  let V := Function.invFunOn F S
  let D := Ico a (0 : ℝ) ×ˢ Icc (0 : ℝ) V₀
  let N := Icc a b ×ˢ Icc (vneg ε) (0 : ℝ)
  have hε : ε ∈ Ioo 0 ε₀ := ⟨he.1,he0⟩
  have hvneg := hvnegAll ε hε
  have hNeg := hNegAll ε hε
  have hMatch := hMatchAll ε hε
  have hbN : b ∈ Icc a b := ⟨hbI.1,le_rfl⟩
  have slice {k : ℕ} {I' J : Set ℝ} {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ k f (I' ×ˢ J)) (hb : b ∈ I') :
      ContDiffOn ℝ k (fun v => f (b,v)) J :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hv => ⟨hb,hv⟩)
  have hφ : ContDiffOn ℝ 3 (fun v => φ (b,v)) S := by
    apply Paste1D.bpChi_paste1D 3 (slice hNeg.2.2.2.2.1 hbN) (slice hPos.2.2.2.2.1 hbI)
    intro j hj
    rw [← GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hvneg) hNeg.2.1 hbN j
      (hNeg.2.2.2.2.1.of_le (by exact_mod_cast hj)) 0 ⟨hvneg.le,le_rfl⟩,
      ← GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hV₀) hPos.2.1 hbI j
        (hPos.2.2.2.2.1.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hV₀.le⟩]
    exact ((hMatch b hbN).1 j hj).symm
  have hωPos : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hPos.2.2.1.log (fun p hp => (hPos.2.2.2.2.2.1 p hp).ne')
  have hωNeg : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) N :=
    hNeg.2.2.1.log (fun p hp => (hNeg.2.2.2.2.2.1 p hp).ne')
  have hω : ContDiffOn ℝ 3 (fun v => Real.log (Ω (b,v))) S := by
    apply Paste1D.bpChi_paste1D 3 (slice hωNeg hbN) (slice hωPos hbI)
    intro j hj
    rw [← GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hvneg) hNeg.2.1 hbN j
      (hωNeg.of_le (by exact_mod_cast hj)) 0 ⟨hvneg.le,le_rfl⟩,
      ← GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hV₀) hPos.2.1 hbI j
        (hωPos.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hV₀.le⟩]
    exact ((hMatch b hbN).2.1 j hj).symm
  change F 0 = 0 at hF0
  change F '' S = T at hImage
  change LeftInvOn V F S at hLeft
  change ContDiffOn ℝ 4 V T at hV
  change ContDiffOn ℝ 4 (fun v => r (b,v)) S at hr
  have hMap : MapsTo V T S := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := (show w ∈ F '' S by rw [hImage]; exact hw)
    rw [hLeft hv]
    exact hv
  have hZero : (0 : ℝ) ∈ S := ⟨hvneg.le,hV₀.le⟩
  have hV0 : V 0 = 0 := by
    have ht := hLeft hZero
    rwa [hF0] at ht
  have hFneg : F (vneg ε) < 0 := by
    have h0image : F 0 ∈ T := by rw [← hImage]; exact mem_image_of_mem _ hZero
    rw [hF0] at h0image
    apply lt_of_le_of_ne h0image.1
    intro heq
    have ht := hLeft (left_mem_Icc.mpr (hvneg.le.trans hV₀.le))
    rw [heq,hV0] at ht
    linarith
  have hA : 0 < max (max CE (4/κ)) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hWpos : 0 < F V₀ :=
    (mul_pos (inv_pos.mpr (by positivity : 0 < 128*(max (max CE (4/κ)) 1)^2)) hV₀).trans_le hWl
  have hV3 : ContDiffOn ℝ 3 V T := hV.of_le (by norm_num)
  exact ⟨hbI,he0,hFneg,hWpos,hV0,hMap,
    contDiffOn_const.mul (hφ.comp hV3 hMap),
    contDiffOn_const.add (hω.comp hV3 hMap),hr.comp hV hMap⟩

end CriticalCollapse.P66ExtB
