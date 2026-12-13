module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalBackground
public import CriticalCollapse.Proofs.P66ExtB.BoundaryFullInputs
public import CriticalCollapse.Proofs.P66ExtB.SourceParameters

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 Elem NCData

/-- Graph node P66-B (P66-BOOTSTRAP L452–472). Apply the six C0-minus
difference families on the source strip with its full G package. The
normalization at the corner follows from outgoing data attainment and
the chart inverse at zero. The two source eta inequalities are explicit. -/
theorem p66B_of_full_strip_source (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0)
    {CS CD η : ℝ} (hCD : 0 ≤ CD)
    (hηn : η ≤ 1/(2*(n : ℝ))) (hηα : η ≤ 2-Elem.b0alpha n) :
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := Elem.b0c n^2
    let α := Elem.b0alpha n
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
    ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*q*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω (Elem.uEps ε,V ε w))
    let dr := fun ε w => r (Elem.uEps ε,V ε w)
    ∀ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      ∀ p ∈ Icc a (Elem.uEps ε) ×ˢ Icc (lo ε) 0, 0 < rε ε p) →
    (∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε → ∀ w ∈ Icc (lo ε) 0,
      φε ε (Elem.uEps ε,w) = dφ ε w ∧
      Real.log (Ωε ε (Elem.uEps ε,w)) = dω ε w ∧
      rε ε (Elem.uEps ε,w) = dr ε w) →
    ∀ (_hStrip2G : ∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      let D := Icc a (Elem.uEps ε) ×ˢ Icc (lo ε) 0
      IsDoubleNullSolution 3 Λ D (Ωε ε) (rε ε) (φε ε) ∧
      ∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        CS⁻¹*H ≤ partialV D (rε ε) p ∧ partialV D (rε ε) p ≤ CS*H ∧
        CS⁻¹*(U^q/H) ≤ Gt36.bondiGamma D (Ωε ε) (rε ε) p ∧
        Gt36.bondiGamma D (Ωε ε) (rε ε) p ≤ CS*(U^q/H) ∧
        CS⁻¹*U^q ≤ (Ωε ε) p ∧ (Ωε ε) p ≤ CS*U^q ∧
        |partialV D (φε ε) p| ≤ CS*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log ((Ωε ε) p)) p| ≤
          CS*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (rε ε)) p| ≤
          CS*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] (φε ε)) p| ≤ CS*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log ((Ωε ε) p))) p| ≤
          CS*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] (rε ε)) p| ≤
          CS*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] (φε ε)) p| ≤
          CS*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))),
    ∀ (_hC0Minus : ∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      let b := Elem.uEps ε
      let Q := Icc a b ×ˢ Icc (vneg ε) 0
      let Qε := Icc a b ×ˢ Icc (lo ε) 0
      ∀ u ∈ Icc a b,
      (∀ i ≤ 2,
        |((radialV Qε (rε ε))^[i] (Gt36.bondiGamma Qε (Ωε ε) (rε ε))) (u,0)-
          ((radialV Q r)^[i] (Gt36.bondiGamma Q Ω r)) (u,0)| ≤
          CD*ε*|u|^(-2-(i : ℝ)-η)) ∧
      |Gt36.bondiGammabar Qε (rε ε) (u,0)-Gt36.bondiGammabar Q r (u,0)| ≤
        CD*ε*|u|^(2-η) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε (rε ε))^[j] (Gt36.bondiGammabar Qε (rε ε))) (u,0)-
          ((radialV Q r)^[j] (Gt36.bondiGammabar Q r)) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε (rε ε))^[j] (φε ε)) (u,0)-(1-ε)*((radialV Q r)^[j] φ) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      |partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)| ≤
        CD*ε*|u|^(1-α-η) ∧
      |radialV Qε (rε ε) (partialU Qε (φε ε)) (u,0)-
        (1-ε)*radialV Q r (partialU Q φ) (u,0)| ≤ CD*ε*|u|^(-2-η)),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let b := Elem.uEps ε
      let Qε := Icc a b ×ˢ Icc (lo ε) 0
      a < b ∧ ε < ε₁ ∧ lo ε < 0 ∧ 0 < W ε ∧
      ∀ u ∈ Icc a b,
        |partialU Qε (φε ε) (u,0)| ≤ (CE+CD)*|u|^(-1 : ℝ) ∧
        |rε ε (u,0)+u/2| ≤ (CE+CD)*|u|^(q+2) ∧
        |partialU Qε (rε ε) (u,0)+1/2| ≤ (CE+CD)*|u|^(q+1) ∧
        |u|/4 ≤ rε ε (u,0) ∧ rε ε (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU Qε (rε ε) (u,0) ∧ -partialU Qε (rε ε) (u,0) ≤ 3/4 := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have ⟨hq, hq1, hη⟩ := source_eta_bound hn (b0c_sq_eq n hn) (η := η)
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UB,VB,CE,hUB,hVB,hCE,hBackground⟩ := physicalBackground_for_p66 n hn Λ hΛ
  obtain ⟨UR,hUR,hRadius⟩ := p66B_uniformRadius_from_traces (C := CE) hCD
    (by linarith : -1 < b0c n^2) (hη.mp hηn)
  refine ⟨min UB UR,VB,CE,lt_min hUB hUR.1,hVB,hCE,?_⟩
  intro q α a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  have haB : |a| ≤ UR := haU.trans (min_le_right _ _)
  obtain ⟨Ω,r,φ,ε₁,hε₁,hε₁₀,hGlobal,hPos,hBg,hDomain,hSlope,hRows,hMatch⟩ :=
    hBackground a V₀ ε₀ ha (haU.trans (min_le_left _ _)) hV₀ hV₀E hε₀
  refine ⟨Ω,r,φ,hGlobal,ε₁,hε₁,hε₁₀,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr Ωε rε φε _hRadiusPos hAttains hStrip hC0
  let Sminus := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  obtain ⟨dJ,hdJ,hJ⟩ := p66Jac_from_background_rows hCE hκ hq hq1 hα
    a V₀ ε₁ Λ ha hV₀ hε₁ Ω r φ vneg Sminus hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨dC,hdC,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) hε₁
  refine ⟨min dC (min dJ 1),lt_min hdC.1 (lt_min hdJ one_pos),?_⟩
  intro ε he b Qε
  have heC : ε ∈ Ioo 0 dC := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heJ : ε ∈ Ioo 0 dJ :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have he1 : ε ≤ 1 := he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he₁,_,hAbs⟩ := hCut ε heC
  have he0 := he₁.2
  have hb : b < 0 := Elem.uEps_neg he.1
  have hab : a < b := by
    rw [abs_of_neg hb,abs_of_neg ha] at hAbs
    linarith
  obtain ⟨_,_,hF0,_,hImage,_,_,hInv,_,_,hWidth,_,_,_⟩ := hJ ε heJ
  have hneg := (hDomain ε he₁).1
  have hz : (0 : ℝ) ∈ oldS ε := ⟨hneg.le,hV₀.le⟩
  change LeftInvOn (V ε) (F ε) (oldS ε) at hInv
  have hV0 : V ε (F ε 0) = 0 := hInv hz
  change F ε 0 = 0 at hF0
  rw [hF0] at hV0
  have hLoLe := mem_image_of_mem (F ε) hz
  change F ε '' oldS ε = Icc (lo ε) (W ε) at hImage
  rw [hImage,hF0] at hLoLe
  have hlo : lo ε < 0 := by
    apply lt_of_le_of_ne hLoLe.1
    intro heq
    have hh := hInv (show vneg ε ∈ oldS ε from ⟨le_rfl,hneg.le.trans hV₀.le⟩)
    change lo ε = 0 at heq
    change V ε (lo ε) = vneg ε at hh
    rw [heq,hV0] at hh
    linarith
  have hA : 0 < max (max CE (4/κ)) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hWidthPos : 0 < (128*(max (max CE (4/κ)) 1)^2)⁻¹*V₀ := by positivity
  have hW : 0 < W ε := hWidthPos.trans_le hWidth
  refine ⟨hab,he0,hlo,hW,?_⟩
  let Q := Icc a b ×ˢ Icc (vneg ε) (0 : ℝ)
  let D := Ico a (0 : ℝ) ×ˢ Icc (0 : ℝ) V₀
  have hloOld := (hDomain ε ⟨he.1,he0⟩).1
  have hSub := (hDomain ε ⟨he.1,he0⟩).2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hloOld)
  have hBgQ := Model2.isDoubleNullSolution_mono hBg hSub hQ
  have hEps := (hStrip ε ⟨he.1,he0⟩ hab).1
  have hSubU : Icc a b ⊆ Ico a (0 : ℝ) := fun u hu => ⟨hu.1,hu.2.trans_lt hb⟩
  have hφeq := seam_partialU_eq hab hb hloOld hV₀
    (hBgQ.2.2.2.2.1.of_le (by norm_num)) (hPos.2.2.2.2.1.of_le (by norm_num))
    (fun _ _ => rfl)
  have hreq := seam_partialU_eq hab hb hloOld hV₀
    (hBgQ.2.2.2.1.of_le (by norm_num)) (hPos.2.2.2.1.of_le (by norm_num))
    (fun _ _ => rfl)
  have hTrace (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Q φ (u,0)| ≤ CE*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CE*|u|^(q+2) ∧
      |partialU Q r (u,0)+1/2| ≤ CE*|u|^(q+1) := by
    obtain ⟨_,_,_,hφ,_,_,hr,hru,_⟩ := hRows a ⟨le_rfl,ha⟩ (u,0) ⟨hSubU hu,le_rfl,hV₀.le⟩
    exact ⟨by rw [hφeq u hu]; exact hφ,hr,by rw [hreq u hu]; exact hru⟩
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun u => rε ε (u,0)-r (u,0))
        (partialU Qε (rε ε) (u,0)-partialU Q r (u,0)) (Icc a b) u :=
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc _ 0 from ⟨hlo.le,le_rfl⟩)
      (hEps.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩)).sub
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc (vneg ε) 0 from ⟨hloOld.le,le_rfl⟩)
      (hBgQ.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hloOld.le,le_rfl⟩))
  have hDiff (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Qε (rε ε) (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) := by
    have ht := (hC0 ε ⟨he.1,he0⟩ hab u hu).2.1
    simp only [Gt36.bondiGammabar] at ht
    have heq : -2*partialU Qε (rε ε) (u,0)-(-2*partialU Q r (u,0)) =
        -2*(partialU Qε (rε ε) (u,0)-partialU Q r (u,0)) := by ring
    rw [heq,abs_mul] at ht
    norm_num at ht
    nlinarith [abs_nonneg (partialU Qε (rε ε) (u,0)-partialU Q r (u,0))]
  have hEnd : rε ε (b,0) = r (b,0) := by
    have ht := (hAttains ε he₁ hab 0 ⟨hlo.le,le_rfl⟩).2.2
    change V ε 0 = 0 at hV0
    simpa only [dr,hV0] using ht
  have hRad := hRadius a b ε hb haB he.1.le he1
    (fun u => r (u,0)) (fun u => rε ε (u,0))
    (fun u => partialU Q r (u,0)) (fun u => partialU Qε (rε ε) (u,0))
    hd hEnd hDiff (fun u hu => (hTrace u hu).2)
  intro u hu
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg ha] at haB
    linarith [hu.1,haB.trans hUR.2]
  have hpower : |u|^(1-α-η) ≤ |u|^(-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith)
  have hDiffφ : |partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*|u|^(-1 : ℝ) := by
    calc
      _ ≤ CD*ε*|u|^(1-α-η) := (hC0 ε ⟨he.1,he0⟩ hab u hu).2.2.2.2.1
      _ ≤ CD*1*|u|^(-1 : ℝ) := by gcongr
      _ = _ := by ring
  have hBase : |(1-ε)*partialU Q φ (u,0)| ≤ CE*|u|^(-1 : ℝ) := by
    rw [abs_mul]
    have hεabs : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-ε)]; linarith [he.1]
    calc
      _ ≤ 1*(CE*|u|^(-1 : ℝ)) := by gcongr; exact (hTrace u hu).1
      _ = _ := one_mul _
  have hTriangle := abs_add_le
    (partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)) ((1-ε)*partialU Q φ (u,0))
  rw [sub_add_cancel] at hTriangle
  refine ⟨?_,hRad u hu⟩
  nlinarith

end CriticalCollapse.P66ExtB
