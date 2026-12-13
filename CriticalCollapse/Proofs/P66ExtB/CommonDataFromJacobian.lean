module

public import CriticalCollapse.Proofs.P66ExtB.JacobianContract

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-CORNER (P66-CLOSE §4.2 C1): common outgoing
C3/C3/C4 datum from the full JAC conclusion and classical background
matching. This qualitative bridge does not take P51E3 or B0 again. -/
theorem prescribedData_from_jacobian {CE κ q : ℝ} :
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0) →
    (∀ ε ∈ Ioo 0 ε₀, IsDoubleNullSolution 3 Λ (N ε) Ω r φ) →
    ∀ (_hP66Jac :
      ∀ ε ∈ Ioo 0 ε₀,
      let u := Elem.uEps ε
      let U := |u|
      let S := Icc (vneg ε) V₀
      let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let T := Icc (F (vneg ε)) (F V₀)
      let V := Function.invFunOn F S
      let l := fun v => Real.log (γ v)
      u ∈ Ico a (0 : ℝ) ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
      LeftInvOn V F S ∧ RightInvOn V F T ∧
      MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
      (128*(max (max CE (4/κ)) 1)^2)⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ (128*(max (max CE (4/κ)) 1)^2)*V₀ ∧
      ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (F V₀),
        let J := derivWithin V T w
        (128*(max (max CE (4/κ)) 1)^2)⁻¹ ≤ 2/(max (max CE (4/κ)) 1)^2 ∧ 2/(max (max CE (4/κ)) 1)^2 ≤ J ∧ J ≤ (128*(max (max CE (4/κ)) 1)^2) ∧
        iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V T w| ≤ 4*ε*(128*(max (max CE (4/κ)) 1)^2)^2*(max (max CE (4/κ)) 1)^2*U^(q+1) ∧
        iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V T w| ≤ 22*ε*(128*(max (max CE (4/κ)) 1)^2)^3*(max (max CE (4/κ)) 1)^4*U^(2*(q+1))),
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
  intro a V₀ ε₀ Λ _ha hV₀ hε₀ Ω r φ vneg hPos hvnegAll hNegAll hJac hMatchAll
  let δ := ε₀
  have hδ : 0 < δ := hε₀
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
  have hε : ε ∈ Ioo 0 ε₀ := he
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
