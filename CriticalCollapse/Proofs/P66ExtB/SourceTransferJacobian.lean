module

public import CriticalCollapse.Proofs.P66ExtB.FullBackgroundInputs
public import CriticalCollapse.Proofs.P66ExtB.TransferContracts
public import CriticalCollapse.Proofs.P66ExtB.TransferSharp

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-TRANS (P66-CLOSE §3; audit correction): retain complete H1-H13, J0/J2/J3/J4/W, and the B0-EXTPOS conclusion on the actual exterior restrictions under its exact source threshold. There is no H7 antecedent or arbitrary-field quantifier in the named B0 premise. Every transfer row is stated directly. -/
theorem prescribedTransfer_of_source_jacobian {CE κ q α : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (_hq : 0 ≤ q) (_hq1 : q ≤ 1)
    (hα : 0 < 2-α) :
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → |a| ≤ U → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0) →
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
    ∀ (_hB0Extpos : ∀ a₁ ∈ I,
      |a₁| ≤ min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α))) →
      ∀ p ∈ Ico a₁ 0 ×ˢ Icc 0 V₀,
        κ/4*|p.1|^(q+2) ≤ partialV (Ico a₁ 0 ×ˢ Icc 0 V₀) r p ∧
        0 < κ/4*|p.1|^(q+2)),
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
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let oldS := Icc (vneg ε) V₀
    let γ := fun v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) oldS v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ t)^(ε*(2-ε))
    let W := F V₀
    let V := Function.invFunOn F oldS
    let b := Elem.uEps ε
    let β := q+1
    let shift := -ε*q*(2-ε)*Real.log |b|
    let φL := fun w => (1-ε)*φ (b,V w)
    let ωL := fun w => shift+Real.log (Ω (b,V w))
    let rL := fun w => r (b,V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      (κ/4)/κJ*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ κJ*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) := by
  dsimp only
  let Uκ := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α)))
  obtain ⟨U,hU,hTransfer⟩ := p66Trans_of_inputs (q := q) (α := α) (by linarith : 0 ≤ CE) hκ hα
  have hUκ : 0 < min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α))) :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hκ (by positivity)) _)
  refine ⟨U,hU,?_⟩
  intro a V₀ ε₀ Λ ha haU hV₀ hε₀ Ω r φ vneg hPos hvnegAll hP51 hB0Full hP66Jac
  have hB0 : ∀ a₁ ∈ Ico a (0 : ℝ),
      |a₁| ≤ min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α))) →
      let Q := Ico a₁ 0 ×ˢ Icc 0 V₀
      ∀ p ∈ Q, κ/4*|p.1|^(q+2) ≤ partialV Q r p ∧ 0 < partialV Q r p := by
    intro a₁ ha₁ hsmall
    dsimp only
    intro p hp
    obtain ⟨hl,hpos⟩ := hB0Full a₁ ha₁ hsmall p hp
    exact ⟨hl,hpos.trans_le hl⟩
  let A := max (max CE (4/κ)) 1
  let κJ := 128*A^2
  let K := 38*κJ^3*A^4
  let D := Ico a (0 : ℝ) ×ˢ Icc (0 : ℝ) V₀
  let oldS := fun ε => Icc (vneg ε) V₀
  let γ := fun ε v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) (oldS ε) v
  let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ ε t)^(ε*(2-ε))
  let W := fun ε => F ε V₀
  let lo := fun ε => F ε (vneg ε)
  let V := fun ε => Function.invFunOn (F ε) (oldS ε)
  let ε₁ := ε₀
  have hε₁ : 0 < ε₁ := hε₀
  have hJacAt (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) := hP66Jac ε he
  have hlo (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : lo ε ≤ 0 := by
    have hvneg := hvnegAll ε ⟨he.1,he.2⟩
    obtain ⟨_,_,hF0,_,hImage,_⟩ := hJacAt ε he
    have him : F ε 0 ∈ Icc (F ε (vneg ε)) (F ε V₀) := by
      rw [← hImage]
      exact mem_image_of_mem _ ⟨hvneg.le,hV₀.le⟩
    change F ε 0 = 0 at hF0
    rw [hF0] at him
    exact him.1
  have hJacInput : ∀ ε ∈ Ioo 0 ε₁,
      F ε 0 = 0 ∧ W ε = F ε V₀ ∧ lo ε = F ε (vneg ε) ∧
      ContDiffOn ℝ 4 (F ε) (Icc (vneg ε) V₀) ∧
      LeftInvOn (V ε) (F ε) (Icc (vneg ε) V₀) ∧
      RightInvOn (V ε) (F ε) (Icc (lo ε) (W ε)) ∧
      let b := Elem.uEps ε
      let S := Icc (lo ε) (W ε)
      let l := fun v => Real.log (Gt36.bondiGamma D Ω r (b,v))
      (∀ w ∈ Icc 0 (W ε),
        let J := derivWithin (V ε) S w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 (V ε) S w =
          ε*(2-ε)*J^2*derivWithin l (Icc 0 V₀) (V ε w) ∧
        |iteratedDerivWithin 2 (V ε) S w| ≤ 4*ε*κJ^2*A^2*|b|^(q+1) ∧
        iteratedDerivWithin 3 (V ε) S w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l (Icc 0 V₀) (V ε w))^2+
            iteratedDerivWithin 2 l (Icc 0 V₀) (V ε w)) ∧
        |iteratedDerivWithin 3 (V ε) S w| ≤ 22*ε*κJ^3*A^4*|b|^(2*(q+1))) ∧
      ContDiffOn ℝ 4 (V ε) S ∧
      κJ⁻¹*V₀ ≤ W ε ∧ W ε ≤ κJ*V₀ ∧
      MapsTo (V ε) (Icc 0 (W ε)) (Icc 0 V₀) := by
    intro ε he
    have hvneg := hvnegAll ε ⟨he.1,he.2⟩
    obtain ⟨huI,he0,hF0,_,hImage,hFreg,hVreg,hLeft,hRight,hMap,hWl,hWu,hrS,hlS,hJ⟩ := hJacAt ε he
    have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
    have hS : UniqueDiffOn ℝ (oldS ε) := uniqueDiffOn_Icc (hvneg.trans hV₀)
    have hDen (v : ℝ) (hv : v ∈ Icc 0 V₀) :
        derivWithin (fun v => r (Elem.uEps ε,v)) (oldS ε) v = partialV D r (Elem.uEps ε,v) := by
      have hs := intervalJets_subset (Icc_subset_Icc hvneg.le le_rfl) hT hS
        (hrS.of_le (by norm_num) : ContDiffOn ℝ 1 (fun v => r (Elem.uEps ε,v)) (oldS ε)) hv
      have heq := GGGou2.iterate_partialV_edge hT hPos.2.1 huI 1
        (hPos.2.2.2.1.of_le (by norm_num)) v hv
      simpa only [iteratedDerivWithin_one,Function.iterate_one] using hs.symm.trans heq.symm
    have heq : EqOn (fun v => Real.log (γ ε v))
        (fun v => Real.log (Gt36.bondiGamma D Ω r (Elem.uEps ε,v))) (Icc 0 V₀) := by
      intro v hv
      simp only [γ,Gt36.bondiGamma,hDen v hv]
    have lj (j : ℕ) (hj : j ≤ 3) (v : ℝ) (hv : v ∈ Icc 0 V₀) :
        iteratedDerivWithin j (fun v => Real.log (γ ε v)) (oldS ε) v =
          iteratedDerivWithin j
            (fun v => Real.log (Gt36.bondiGamma D Ω r (Elem.uEps ε,v))) (Icc 0 V₀) v := by
      rw [← intervalJets_subset (Icc_subset_Icc hvneg.le le_rfl) hT hS
        (hlS.of_le (by exact_mod_cast hj)) hv,iteratedDerivWithin_congr heq hv]
    refine ⟨hF0,rfl,rfl,hFreg,hLeft,hRight,?_,hVreg,hWl,hWu,hMap⟩
    intro w hw
    obtain ⟨hloJ,hlJ,huJ,hid2,hb2,hid3,hb3⟩ := hJ w hw
    have lj1 := lj 1 (by omega) (V ε w) (hMap hw)
    have lj2 := lj 2 (by omega) (V ε w) (hMap hw)
    simp only [iteratedDerivWithin_one] at lj1
    refine ⟨hloJ,hlJ,huJ,?_,hb2,?_,hb3⟩
    · change iteratedDerivWithin 2 (V ε) (Icc (lo ε) (W ε)) w =
        ε*(2-ε)*(derivWithin (V ε) (Icc (lo ε) (W ε)) w)^2*
          derivWithin (fun v => Real.log (γ ε v)) (oldS ε) (V ε w) at hid2
      rwa [lj1] at hid2
    · change iteratedDerivWithin 3 (V ε) (Icc (lo ε) (W ε)) w =
        ε*(2-ε)*(derivWithin (V ε) (Icc (lo ε) (W ε)) w)^3*
          (2*(ε*(2-ε))*(derivWithin (fun v => Real.log (γ ε v)) (oldS ε) (V ε w))^2+
            iteratedDerivWithin 2 (fun v => Real.log (γ ε v)) (oldS ε) (V ε w)) at hid3
      rwa [lj1,lj2] at hid3
  obtain ⟨δ,hδ,hResult⟩ := hTransfer a V₀ ε₁ Λ ha haU hV₀ hε₁ Ω r φ lo W V F
    vneg hPos hlo (hP51 a ⟨le_rfl,ha⟩) hJacInput
  obtain ⟨δκ,hδκ,hCutκ⟩ := cutoff_uniform_threshold hUκ hε₁
  refine ⟨min δ (min ε₁ δκ),lt_min hδ (lt_min hε₁ hδκ.1),?_⟩
  intro ε he
  have heδ : ε ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have he₁ : ε ∈ Ioo 0 ε₁ :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heκ : ε ∈ Ioo 0 δκ :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have huκ := (hCutκ ε heκ).2.2.le
  have hvneg := hvnegAll ε ⟨he₁.1,he₁.2⟩
  let b := Elem.uEps ε
  obtain ⟨huI,_,_,hEnds,_,_,hVreg,_,_,hMap,hWl,hWu,hrS,_,hJ⟩ := hJacAt ε he₁
  have hA : 1 ≤ A := le_max_right _ _
  have hκJ : 0 < κJ := by dsimp [κJ]; positivity
  have hWpos : 0 < W ε := (mul_pos (inv_pos.mpr hκJ) hV₀).trans_le hWl
  have hWP : UniqueDiffOn ℝ (Icc (0 : ℝ) (W ε)) := uniqueDiffOn_Icc hWpos
  have hWF : UniqueDiffOn ℝ (Icc (lo ε) (W ε)) := uniqueDiffOn_Icc hEnds
  have hT : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
  have hRreg : ContDiffOn ℝ 1 (fun v => r (b,v)) (Icc 0 V₀) :=
    (hrS.of_le (by norm_num)).mono (Icc_subset_Icc hvneg.le le_rfl)
  have hVpos : ContDiffOn ℝ 1 (V ε) (Icc 0 (W ε)) :=
    (hVreg.of_le (by norm_num)).mono (Icc_subset_Icc (hlo ε he₁) le_rfl)
  have hJpos (w : ℝ) (hw : w ∈ Icc 0 (W ε)) :
      κJ⁻¹ ≤ derivWithin (V ε) (Icc 0 (W ε)) w ∧
      derivWithin (V ε) (Icc 0 (W ε)) w ≤ κJ := by
    have hvjet := intervalJets_subset (Icc_subset_Icc (hlo ε he₁) le_rfl) hWP hWF
      (hVreg.of_le (by norm_num) : ContDiffOn ℝ 1 (V ε) (Icc (lo ε) (W ε))) hw
    simp only [iteratedDerivWithin_one] at hvjet
    rw [hvjet]
    obtain ⟨h0,h1,h2,_⟩ := hJ w hw
    exact ⟨h0.trans h1,h2⟩
  let Q := Ico b (0 : ℝ) ×ˢ Icc (0 : ℝ) V₀
  have hb : b < 0 := Elem.uEps_neg he.1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Ico b 0).prod hT
  have hQD : Q ⊆ D := fun p hp => ⟨⟨huI.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hSlope (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      (κ/4)*|b|^(q+2) ≤ derivWithin (fun v => r (b,v)) (Icc 0 V₀) v ∧
      derivWithin (fun v => r (b,v)) (Icc 0 V₀) v ≤ CE*|b|^(q+2) := by
    have hj := GGGou2.iterate_partialV_edge hT hPos.2.1 huI 1
      (hPos.2.2.2.1.of_le (by norm_num)) v hv
    simp only [Function.iterate_one,iteratedDerivWithin_one] at hj
    rw [← hj]
    have hl := (hB0 b huI huκ (b,v) ⟨⟨le_rfl,hb⟩,hv⟩).1
    rw [Model2.partialV_subset hQD hQ ⟨⟨le_rfl,hb⟩,hv⟩
      (hPos.2.2.2.1.differentiableOn (by norm_num) (b,v) ⟨huI,hv⟩)] at hl
    obtain ⟨_,_,_,_,_,_,_,_,_,hrRows,_⟩ := hP51 a ⟨le_rfl,ha⟩ (b,v) ⟨huI,hv⟩
    have hu := (le_abs_self _).trans (hrRows 1 (by omega))
    refine ⟨hl,?_⟩
    simpa only [Function.iterate_one,Nat.cast_one,one_mul,
      show q+1+1 = q+2 by ring] using hu
  have hSharp := transferredRadius_sharpBounds hκJ (by positivity : 0 ≤ κ/4)
    (Real.rpow_nonneg (abs_nonneg b) (q+2)) hWP hRreg hVpos hMap hJpos hSlope
  obtain ⟨hφreg,hωreg,hrreg,hBounds⟩ := hResult ε heδ
  refine ⟨hφreg,hωreg,hrreg,?_⟩
  intro w hw
  obtain ⟨hφ,hω,hr,_,_,hRay,hψ,hωinc,hrinc⟩ := hBounds w hw
  have hs := hSharp w hw
  have hExp : q+1+1 = q+2 := by ring
  refine ⟨hφ,hω,hr,?_,?_,hRay,hψ,hωinc,hrinc⟩
  · simpa only [hExp] using hs.1
  · simpa only [hExp] using hs.2

end CriticalCollapse.P66ExtB
