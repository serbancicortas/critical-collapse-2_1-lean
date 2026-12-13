module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedGeometry
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedSharpScalar
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundRadial
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AttainedBondi
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BondiMatching
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CoarseSecondRadial

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem NCData O2Chain Rrx294 FirstStripCorrected
set_option autoImplicit false

/-- The six Bondi difference estimates on every development with the prescribed
centre and terminal trace, with the estimate constant fixed before the cone. -/
theorem firstStrip_prescribedBondiDifferences
    (existence : Skel.RIIE1_E)
    (bondi : Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2-α)/40 ∧ ∀ η ∈ Ioc (0:ℝ) η₀,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
      HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) (min E (eps1 a)),
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps a t c Λ ε
      let S := RrChainC.firstStrip c Λ a ε
      let D := I ∪ S
      let DB := b0D a
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let Ω := paperLapse n Ωb
      ∀ Ωε rε φε, IsDoubleNullSolution 3 Λ D Ωε rε φε →
        HasCenterData D (phiCenterLog d) Ωε rε φε →
        (∀ v, (t,v) ∈ I → rε (t,v) = r (t,v) ∧ φε (t,v) = (1-ε)*φ (t,v)) →
      let γε := Gt36.bondiGamma D Ωε rε
      let γ := Gt36.bondiGamma DB Ω r
      let V := fun p : ℝ × ℝ => |b0Vchart n p.2|
      let γbar := Gt36.bondiGammabar DB r
      let γbarε := Gt36.bondiGammabar D rε
      let Dr := BdBondi.radial DB r
      let Drε := BdBondi.radial D rε
      let N := partialU DB φ
      let Nε := partialU D φε
      ∀ p ∈ S,
        let x := |p.1|
        let error := ε * V p * x^(-10 : ℝ)
        (∀ i : ℕ, i ≤ 2 →
          |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ C * (ε * x^(-2 - (i : ℝ) - η) + error)) ∧
        |γbarε p - γbar p| ≤ C * ε * x^(2 - η) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φε p - (1 - ε) * (Dr^[j]) φ p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        |Nε p - (1 - ε) * N p| ≤ C * ε * x^(1 - α - η) ∧
        |Drε Nε p - (1 - ε) * Dr N p| ≤ C * (ε * x^(-2 - η) + error) := by
  intro c α
  obtain ⟨ηb,hηb,lim,Bd⟩ := bondi n hn Λ hΛ
  obtain ⟨ηq,hηq,_,Co⟩ := FirstStripD2.firstStrip_coarseSecondRadial n hn Λ hΛ
  obtain ⟨ηs,hηs,_,Sh⟩ := firstStrip_prescribedSharpDifferences hn hΛ
  obtain ⟨ηw,hηw,_,W⟩ := firstStrip_prescribedClosedBootstrap n hn Λ hΛ
  let cap := min ηb (min ηq (min ηs (min ηw 1)))
  refine ⟨cap,lt_min hηb (lt_min hηq (lt_min hηs (lt_min hηw one_pos))),(min_le_left _ _).trans lim,?_⟩
  intro η hη
  have par {z : ℝ} (h : cap ≤ z) : η ∈ Ioc 0 z := ⟨hη.1,hη.2.trans h⟩
  let θ := η/(40*(n:ℝ))
  obtain ⟨Bg,hBg,Ug,hUg,Eg,hEg,G⟩ := firstStrip_prescribedGeometry existence hn hΛ
  obtain ⟨Cw,hCw,_,_,_,_,Uw,hUw,Ew,hEw,_,weak⟩ := W η (par (by simp [cap,min_le_iff]))
  obtain ⟨A,hA,Ua,hUa,Ea,hEa,Coef⟩ := firstStrip_bondiCoefficients_of_weakLogs hn hΛ hBg
    (show 0 < 2*Cw from mul_pos two_pos hCw)
  obtain ⟨Bf,hBf,_,_,Uf,hUf,Ef,hEf,First⟩ := Sh η (par (by simp [cap,min_le_iff]))
  obtain ⟨Br,hBr,Ur,hUr,Er,hEr,Trace⟩ := firstStrip_prescribedRegionIBondi hn hΛ (par (by simp [cap,min_le_iff]))
  obtain ⟨Uh,hUh,Eh,hEh,Bh,hBh,High⟩ := firstStrip_prescribedBondiBounds_of_riiE1E existence n hn Λ hΛ
  let K := max A Bf
  have hK : 0 < K := hA.trans_le (le_max_left _ _)
  obtain ⟨Bq,hBq,Uq,hUq,Eq,hEq,Paired⟩ := Co η (par (by simp [cap,min_le_iff])) K hK Br hBr
  let L := max K Bq
  have hL : 0 < L := hK.trans_le (le_max_left _ _)
  obtain ⟨C,hC,Ub,hUb,Eb,hEb,_,Run⟩ := Bd η (par (min_le_left _ _)) L hL Bh hBh Br hBr
  obtain ⟨Uo,hUo,Order⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min Uo (min Ug (min Uw (min Ua (min Uf (min Ur (min Uh (min Uq Ub)))))))
  let E := min (1/16) (min Eg (min Ew (min Ea (min Ef (min Er (min Eh (min Eq Eb)))))))
  refine ⟨C,hC,U,lt_min hUo.1 (lt_min hUg (lt_min hUw (lt_min hUa (lt_min hUf (lt_min hUr
    (lt_min hUh (lt_min hUq hUb))))))),E,lt_min (by norm_num) (lt_min hEg (lt_min hEw (lt_min hEa (lt_min hEf
    (lt_min hEr (lt_min hEh (lt_min hEq hEb))))))),?_⟩
  intro a ha V₀ hV Ωb rb φb sol cen ε he t d I S D DB r φ Ω Oe re fe se ce tr
  have cone {Z : ℝ} (hz : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (hz : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) := ⟨he.1,he.2.trans_le (min_le_min hz le_rfl)⟩
  obtain ⟨ht,_,hw,_,hDB,hI,hS,G⟩ := G a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε (cut (by simp [E,min_le_iff]))
  obtain ⟨ci,traceD,pos,geo⟩ := G Oe re fe se ce tr
  have sd : S ⊆ D := subset_union_right
  have pv := fun p (hp : p ∈ S) => pos p (sd hp)
  have logs := weak a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) Oe re fe ht hDB se ce ci tr pv
  have co := Coef a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    ⟨he.1,(cut (Z := Ea) (by simp [E,min_le_iff])).2.trans_le (min_le_left _ _)⟩ D Oe re
  have cRows (p : ℝ × ℝ) (hp : p ∈ S) := co p hp (geo p hp).1 (geo p hp).2.1 (pv p hp)
    (geo p hp).2.2.1 (logs p hp).2.2.1 (logs p hp).2.2.2
  have fRows := (First a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) Oe re fe ht hDB se ce ci tr pv).1
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV sol).1
  obtain ⟨_,_,TR⟩ := Trace a (cone (by simp [U,min_le_iff]))
  have ri := (TR Ω r φ hPaper cen ε (cut (by simp [E,min_le_iff])) D Oe re fe subset_union_left se ce tr pos).1
  have width := (Order c (b0c_sq_eq n hn) a (cone (min_le_left _ _)) ε (cut (min_le_left _ _))).2.1
  have trace := fun u (hu : u ∈ Icc a t) => ri (u,vCurve d Λ u)
    (show (u,vCurve d Λ u) ∈ I from ⟨hu.1,hu.2,by simpa only [Eps290.vCurveEps_eq_vCurve,d,cEps] using (width u hu).le,
      by rw [Eps290.vCurveEps_eq_vCurve]⟩)
  have hD : regionIEpsSet c Λ a ε ∪ regionIIEpsS1Set c Λ a ε = D := congrArg₂ (· ∪ ·) hI hS
  have high := High a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) Oe re fe (hD.symm ▸ se) (hD.symm ▸ ce) (hD.symm ▸ traceD)
  dsimp only at high
  rw [hD,hS] at high
  have enlarge {x v k b : ℝ} (hk : 0 < k) (hle : k ≤ b) (h : |x| ≤ k*v) : |x| ≤ b*v :=
    h.trans (mul_le_mul_of_nonneg_right hle (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hk))
  have firstRows (b : ℝ) (hb : Bf ≤ b) (z : ℝ × ℝ) (hz : z ∈ EpsChainB.firstStripV n c Λ a ε) := by
    obtain ⟨f₁,f₂,f₃,f₄,f₅⟩ := fRows z hz
    simp only [mul_assoc] at f₁ f₂ f₃ f₄ f₅
    exact And.intro (enlarge hBf hb f₁) (And.intro (enlarge hBf hb f₂) (And.intro (enlarge hBf hb f₃) (And.intro (enlarge hBf hb f₄) (enlarge hBf hb f₅))))
  have sizeRows (b : ℝ) (hb : A ≤ b) (p : ℝ × ℝ) (hp : p ∈ S) := by
    obtain ⟨rl,ru,el,eu,dv,de,dl,g,gu,bar,bare,N,F,TH,lg,lm⟩ := cRows p hp
    simp only [mul_assoc] at lg lm
    have hr := mul_le_mul_of_nonneg_right hb (abs_nonneg p.1)
    have hs := div_le_div_of_nonneg_left (abs_nonneg p.1) hA hb
    exact And.intro (hs.trans rl) <|
      And.intro (ru.trans hr) <|
      And.intro (hs.trans el) <|
      And.intro (eu.trans hr) <|
      And.intro (dv) <|
      And.intro (de) <|
      And.intro ((div_le_div_of_nonneg_left (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) hA hb).trans dl) <|
      And.intro (g) <|
      And.intro (gu.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (abs_nonneg _) _))) <|
      And.intro (bar.trans hb) <|
      And.intro (bare.trans hb) <|
      And.intro (enlarge hA hb N) <|
      And.intro (enlarge hA hb F) <|
      And.intro (enlarge hA hb TH) <|
      And.intro (enlarge hA hb lg) <|
      enlarge hA hb lm
  have q := Paired a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) D Oe re fe sd se
    (by simpa only [mul_assoc] using sizeRows K (le_max_left _ _))
    (by simpa only [mul_assoc] using firstRows K (le_max_right _ _)) trace
  apply Run a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) D Oe re fe sd se
  · simpa only [mul_assoc] using sizeRows L ((le_max_left _ _).trans (le_max_left _ _))
  · simpa only [mul_assoc] using firstRows L ((le_max_right _ _).trans (le_max_left _ _))
  · exact high
  · exact trace
  · intro p hp
    have row := q p hp
    simp only [mul_assoc] at row ⊢
    exact enlarge hBq (le_max_right _ _) row

end CriticalCollapse.Cond
