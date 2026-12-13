module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeBondi
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.RetainedCone

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull P66ExtA

/-- Read the attained absolute Bondi rows in the native exterior fields,
including the profile regularity on the whole closed radial image. -/
theorem exteriorNative_bondiSizes {Λ a t W B C : ℝ} (ht : t < 0) (hW : 0 < W)
    (hB : 0 < B) (hBC : B ≤ C)
    {Ω r φ O R F : ℝ × ℝ → ℝ} :
    let Q := exteriorRectangle a t W
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ p ∈ Q, 0 < partialV Q r p) →
    EqOn Ω O Q → EqOn r R Q → EqOn φ F Q →
    (∀ u ∈ Icc a t,
      let R₀ := fun v => R (u,v)
      let J := Icc (R₀ 0) (R₀ W)
      let V := Function.invFunOn R₀ (Icc 0 W)
      let γ := fun ρ => Gt36.bondiGamma Q O R (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q R (u,V ρ)
      let Φ := fun ρ => F (u,V ρ)
      let N := fun ρ => partialU Q F (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧ ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ Icc 0 W,
        B⁻¹/|u|^2 ≤ γ (R₀ v) ∧ γ (R₀ v) ≤ B/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j γ J (R₀ v)| ≤ B/|u|^(j+2)) ∧
        |g (R₀ v)| ≤ B ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j g J (R₀ v)| ≤ B/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j Φ J (R₀ v)| ≤ B/|u|^j) ∧
        |N (R₀ v)| ≤ B/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j N J (R₀ v)| ≤ B/|u|^(j+1))) →
    let Γ := Gt36.bondiGamma Q Ω r
    let G := Gt36.bondiGammabar Q r
    let N := partialU Q φ
    (∀ u ∈ Icc a t,
      let J := Icc (r (u,0)) (r (u,W))
      ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r Γ 0 u) J ∧
      ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r G 0 u) J ∧
      ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r φ 0 u) J ∧
      ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r N 0 u) J) ∧
    ∀ p ∈ Q,
      let x := |p.1|
      C⁻¹*x^(-2:ℝ) ≤ Γ p ∧ Γ p ≤ C*x^(-2:ℝ) ∧ |G p| ≤ C ∧ |N p| ≤ C*x^(-1:ℝ) ∧
      ∀ j ∈ Icc (1:ℕ) 3,
        |exteriorBondiRadialAt Q r Γ j p.1 (r p)| ≤ C*x^(-2-(j:ℝ)) ∧
        |exteriorBondiRadialAt Q r G j p.1 (r p)| ≤ C*x^(-(j:ℝ)) ∧
        |exteriorBondiRadialAt Q r φ j p.1 (r p)| ≤ C*x^(-(j:ℝ)) ∧
        |exteriorBondiRadialAt Q r N j p.1 (r p)| ≤ C*x^(-1-(j:ℝ)) := by
  intro Q hSol hPos eO er ef hRows Γ G N
  have hC := hB.trans_le hBC
  have eΓ : EqOn Γ (Gt36.bondiGamma Q O R) Q := fun p hp => by
    change Ω p / partialV Q r p = O p / partialV Q R p
    rw [eO hp,Calc.partialV_congr er hp]
  have eG : EqOn G (Gt36.bondiGammabar Q R) Q := fun p hp => by
    change -2 * partialU Q r p = -2 * partialU Q R p
    rw [Calc.partialU_congr er hp]
  have eN : EqOn N (partialU Q F) Q := fun p hp => Calc.partialU_congr ef hp
  have hProfile (u : ℝ) (hu : u ∈ Icc a t) :
      let J := Icc (r (u,0)) (r (u,W))
      let J' := Icc (R (u,0)) (R (u,W))
      let P := fun (f : ℝ × ℝ → ℝ) ρ => f (u,Function.invFunOn (fun v => R (u,v)) (Icc 0 W) ρ)
      J = J' ∧
      ∀ {f f' : ℝ × ℝ → ℝ}, EqOn f f' Q →
        EqOn (exteriorBondiRadialAt Q r f 0 u) (P f') J' ∧
        ∀ j : ℕ, ∀ v ∈ Icc 0 W,
          exteriorBondiRadialAt Q r f j u (r (u,v)) = iteratedDerivWithin j (P f') J' (R (u,v)) := by
    intro J J' P
    have hSlice : BondiConv2.fixedUSlice Q u = Icc 0 W := by
      ext v
      exact ⟨fun hv => hv.2,fun hv => ⟨hu,hv⟩⟩
    have hp (v : ℝ) (hv : v ∈ Icc 0 W) : (u,v) ∈ Q := ⟨hu,hv⟩
    have hMono := exteriorSlice_strictMono (hSol.2.2.2.1.differentiableOn (by decide))
      hp (fun v hv => hPos _ (hp v hv))
    have hMono' : StrictMonoOn (fun v => R (u,v)) (Icc 0 W) := by
      intro v hv z hz h
      change R (u,v) < R (u,z)
      rw [← er (hp v hv),← er (hp z hz)]
      exact hMono hv hz h
    have hCont : ContinuousOn (fun v => r (u,v)) (Icc 0 W) :=
      hSol.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hp
    have hI : (fun v => r (u,v)) '' Icc 0 W = J :=
      hCont.image_Icc_of_monotoneOn hW.le hMono.monotoneOn
    have eJ : J = J' := by
      change Icc (r (u,0)) (r (u,W)) = _
      rw [er (hp 0 ⟨le_rfl,hW.le⟩),er (hp W ⟨hW.le,le_rfl⟩)]
    refine ⟨eJ,?_⟩
    intro f f' hff
    obtain ⟨eIm,eP⟩ := exteriorNative_profile_congr (u := u) er hff
      (by rw [hSlice]; exact hMono'.injOn)
    rw [hSlice, hI, eJ] at eIm
    rw [hSlice,← eIm] at eP
    refine ⟨?_,?_⟩
    · intro ρ hρ
      simpa only [exteriorBondiRadialAt,hSlice,iteratedDerivWithin_zero] using eP hρ
    · intro j v hv
      unfold exteriorBondiRadialAt
      simp only [hSlice,hI,eJ]
      rw [iteratedDerivWithin_congr eP (eJ ▸ hI ▸ mem_image_of_mem (fun w => r (u,w)) hv),
        er (hp v hv)]
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨eJ,h⟩ := hProfile u hu
    obtain ⟨g₁,g₂,g₃,g₄,_⟩ := hRows u hu
    rw [eJ]
    exact ⟨g₁.congr (h eΓ).1,g₂.congr (h eG).1,g₃.congr (h ef).1,g₄.congr (h eN).1⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain ⟨_,jet⟩ := hProfile u hu
    obtain ⟨_,_,_,_,rows⟩ := hRows u hu
    obtain ⟨glo,ghi,gk,g0,gbk,fk,n0,nk⟩ := rows v hv
    have hSlice : BondiConv2.fixedUSlice Q u = Icc 0 W := by
      ext w
      exact ⟨fun hw => hw.2,fun hw => ⟨hu,hw⟩⟩
    have hrR := hSol.2.2.2.1.differentiableOn (by decide)
    have hp (w : ℝ) (hw : w ∈ Icc 0 W) : (u,w) ∈ Q := ⟨hu,hw⟩
    have hinv := (exteriorSlice_strictMono hrR hp (fun w hw => hPos _ (hp w hw))).injOn
    have zero {f : ℝ × ℝ → ℝ} :
        exteriorBondiRadialAt Q r f 0 u (r (u,v)) = f (u,v) := by
      simp only [exteriorBondiRadialAt,hSlice,iteratedDerivWithin_zero,hinv.leftInvOn_invFunOn hv]
    have zΓ := (jet eΓ).2 0 v hv
    have zG := (jet eG).2 0 v hv
    have zN := (jet eN).2 0 v hv
    simp only [zero,iteratedDerivWithin_zero] at zΓ zG zN
    dsimp only at zΓ zG zN glo ghi g0 n0
    rw [← zΓ] at glo ghi
    rw [← zG] at g0
    rw [← zN] at n0
    dsimp only [Prod.fst]
    have hx : 0 ≤ |u| := abs_nonneg _
    have up {z w : ℝ} (h : z ≤ B*w) (hw : 0 ≤ w) :=
      h.trans (mul_le_mul_of_nonneg_right hBC hw)
    have down {z w : ℝ} (h : B⁻¹*w ≤ z) (hw : 0 ≤ w) :=
      (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBC) hw).trans h
    have powInv (j : ℕ) : (|u|:ℝ)^(-(j:ℝ)) = (|u|^j)⁻¹ := by
      rw [Real.rpow_neg hx,Real.rpow_natCast]
    have exp₂ : |u|^(-2:ℝ) = (|u|^(2:ℕ))⁻¹ := powInv 2
    refine ⟨down (by simpa only [exp₂,div_eq_mul_inv] using glo) (by positivity),
      up (by simpa only [exp₂,div_eq_mul_inv] using ghi) (by positivity),
      g0.trans hBC,up (by simpa only [Real.rpow_neg_one,div_eq_mul_inv] using n0) (by positivity),?_⟩
    intro j hj
    rw [(jet eΓ).2 j v hv,(jet eG).2 j v hv,(jet ef).2 j v hv,(jet eN).2 j v hv]
    have expΓ : (-2-(j:ℝ)) = -((j+2:ℕ):ℝ) := by push_cast; ring
    have expN : (-1-(j:ℝ)) = -((j+1:ℕ):ℝ) := by push_cast; ring
    rw [expΓ,expN,powInv,powInv,powInv]
    exact ⟨up (by simpa only [div_eq_mul_inv] using gk j hj) (by positivity),
      up (by simpa only [div_eq_mul_inv] using gbk j hj) (by positivity),
      up (by simpa only [div_eq_mul_inv] using fk j hj) (by positivity),
      up (by simpa only [div_eq_mul_inv] using nk j hj) (by positivity)⟩

end CriticalCollapse.Cond
