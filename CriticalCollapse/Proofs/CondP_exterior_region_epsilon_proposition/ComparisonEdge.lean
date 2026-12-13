module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FiniteBackground
public import CriticalCollapse.Proofs.RrChainE.SourceRayGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

/-- Transfer the sharp Region II incoming radius and scalar asymptotics to the zero
edge of an arbitrary supplied full-cone background with the prescribed center. -/
theorem exteriorComparison_backgroundLeadingEdge (n : ℕ) (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U VStar A : ℝ, 0 < U ∧ 0 < VStar ∧ 0 < A ∧
      ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) VStar, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n))
        (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      ∀ u ∈ Ico a 0,
        |partialU (b0P n a V₀) r (u,0)+1/2| ≤ A*|u|^2 ∧
        abs (partialU (b0P n a V₀) φ (u,0) - b0c n / |u|) ≤ A*|u|^(1-b0alpha n) := by
  obtain ⟨UB,VStar,_,A,_,hUB,hVStar,_,hA,_,canonical⟩ :=
    BnChainB.b0Bg_source_with_exterior_limits n hn Λ hΛ
  obtain ⟨UD,hUD,hDom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min UB UD
  refine ⟨U,VStar,A,lt_min hUB hUD,hVStar,hA,?_⟩
  intro a ha V₀ hV₀ Ω r φ hSol hCenter
  have haB : |a| ≤ UB := by
    rw [abs_of_neg ha.2]
    exact (neg_le.mp ha.1).trans (min_le_left _ _)
  have haD : a ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩
  obtain ⟨Ω',r',φ',_,_,_,_,_,hPhysical',hMono',_,_,_,_,_,hTable,_⟩ :=
    canonical a V₀ haB ha.2 hV₀.1 hV₀.2
  have hDiag := (CovRootA.covPaperCentre_fromSolution_of_inputs hn ha.2 hV₀.1 hPhysical').2
  obtain ⟨_,er,eφ⟩ := exteriorFinite_negativeAgreement hn hΛ ha.2 hV₀.1
    hSol hPhysical'.1 hCenter hDiag (fun p hp => (hMono' p hp).2.2)
  let D := toUV n '' B0.regionII n Λ a
  let P := b0P n a V₀
  have hRII : B0.regionII n Λ a = CriticalCollapse.regionII (b0c n) Λ a :=
    B0ChainA.hyp51_frozen_region hn Λ a
  have hDpaper : CriticalCollapse.regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a = b0D a :=
    hDom (b0c n) (b0c_sq_eq n hn) a haD
  have hPaper : B0.regionII n Λ a ⊆ b0D a := by
    rw [hRII, ← hDpaper]
    exact subset_union_right
  have hD : D ⊆ P := by
    rintro p ⟨p',hp',rfl⟩
    obtain ⟨hu,huv,hv⟩ := hPaper hp'
    have hu0 := huv.trans_lt hv
    exact ⟨hu,hu0,(b0Vchart_le_iff (by omega : 1 ≤ n) hu0 hv).mpr huv,
      (b0Vchart_neg hv).le.trans hV₀.1.le⟩
  have hDiff : UniqueDiffOn ℝ D := by
    rw [show D = regionIIV n (b0c n) Λ a from (B0ChainA.hyp51_frozen_chart hn Λ a).1]
    exact Rii283.regionIIV_uniqueDiffOn hn (b0c_sq_eq n hn) hΛ
  have he : EqOn φ φ' D := by
    rintro p ⟨p',hp',rfl⟩
    exact eφ (hPaper hp')
  have hSub : D ∪ coneC0minus a ⊆ P := by
    apply union_subset hD
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.symm.le,hp.2.2.le.trans hV₀.1.le⟩
  intro u hu
  constructor
  · apply B0ChainA.hyp51_bound_at_cone (by omega : 1 ≤ n) hΛ hu
      (f := fun p => partialU P r p+1/2) (e := fun _ => 0)
      (((DoubleNull.contDiffOn_partialU (n := 2) (hSol.2.2.2.1.of_le (by norm_num))
        hSol.2.1).continuousOn.mono hSub).add continuousOn_const) tendsto_const_nhds
    intro v hv
    have hp : (u,v) ∈ D := (B0.reg41_region_iff (by omega : 1 ≤ n) hΛ).2 ⟨hu.1,hu.2,hv.1.le,hv.2⟩
    have eqR : EqOn r r' D := by
      rintro p ⟨q,hq,rfl⟩
      exact er (hPaper hq)
    rw [← Model2.partialU_subset hD hDiff hp
      (hSol.2.2.2.1.differentiableOn (by decide) _ (hD hp)),partialU_congr eqR hp,add_zero]
    exact (hTable.2.1 _ hp).2.1
  · apply RrChainE.rm61omega_asymptoticAtEdge (by omega : 1 ≤ n) hΛ hu
    refine ⟨(DoubleNull.contDiffOn_partialU (n := 2)
      (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.mono hSub,?_⟩
    intro p hp
    rw [← Model2.partialU_subset hD hDiff hp
      (hSol.2.2.2.2.1.differentiableOn (by norm_num) p (hD hp)), partialU_congr he hp]
    exact (hTable.1 p hp).2.2.2.2.2.2.2.2.1

/-- Transfer the Region II leading incoming scalar asymptotic to the zero
edge of an arbitrary supplied full-cone background with the prescribed center. -/
theorem exteriorComparison_backgroundScalarEdge (n : ℕ) (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U VStar A : ℝ, 0 < U ∧ 0 < VStar ∧ 0 < A ∧
      ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) VStar, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n))
        (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      ∀ u ∈ Ico a 0,
        abs (partialU (b0P n a V₀) φ (u,0) - b0c n / |u|) ≤ A*|u|^(1-b0alpha n) := by
  obtain ⟨U,V,A,hU,hV,hA,rows⟩ := exteriorComparison_backgroundLeadingEdge n hn hΛ
  exact ⟨U,V,A,hU,hV,hA,fun a ha v hv Ω r φ hs hc u hu => (rows a ha v hv Ω r φ hs hc u hu).2⟩

/-- On the corrected rectangle, Ray-u recovers the logarithmic-lapse
comparison from the two incoming derivative comparisons and terminal trace. -/
theorem exteriorComparison_logLapse_from_edge {n : ℕ} (hn : 4 ≤ n)
    {A B η : ℝ} (hA : 4 ≤ A) (hB : 0 ≤ B)
    (hη : η ∈ Ioc (0 : ℝ) ((2-b0alpha n)/4)) :
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    ∃ U δ Cω Cη : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < Cω ∧ 0 < Cη ∧
    ∀ {Λ a b ε : ℝ} {D PT : Set (ℝ × ℝ)} {Ω r φ ΩT rT φT : ℝ × ℝ → ℝ},
      -U ≤ a → a ≤ b → b < 0 → ε ∈ Icc 0 δ →
      IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ PT ΩT rT φT →
      (∀ u ∈ Icc a b, (u,0) ∈ D ∧ (u,0) ∈ PT) →
      (∀ u ∈ Icc a b,
        |r (u,0) - |u|/2| ≤ A*|u|^(q+2) ∧
        |partialU D r (u,0)+1/2| ≤ A*|u|^(q+1) ∧
        abs (partialU D φ (u,0)-c/|u|) ≤ A*|u|^(1-α)) →
      (∀ u ∈ Icc a b,
        |Gt36.bondiGammabar PT rT (u,0)-Gt36.bondiGammabar D r (u,0)| ≤ B*ε*|u|^(2-η) ∧
        |partialU PT φT (u,0)-(1-ε)*partialU D φ (u,0)| ≤ B*ε*|u|^(1-α-η)) →
      rT (b,0) = r (b,0) → ΩT (b,0) = |b|^(-(ε*q*(2-ε)))*Ω (b,0) →
      ∀ u ∈ Icc a b,
        |Real.log (ΩT (u,0))-Real.log (Ω (u,0))| ≤ Cω*ε*(1+Real.log (1/|u|)) ∧
        Cω*ε*(1+Real.log (1/|u|)) ≤ Cη*ε*|u|^(-η) := by
  intro c q α
  obtain ⟨hqlo,hqhi⟩ := (b0Par_c_sq_mem n hn).1
  have hc : |c| ≤ 1 := by
    change |b0c n| ≤ 1
    rw [abs_of_pos (b0Par_c_pos n hn)]
    nlinarith only [hqhi,sq_nonneg (b0c n-1)]
  have hα0 : 0 ≤ α := by dsimp [α,b0alpha]; positivity
  have hgap := (b0Par_two_sub_alpha n hn).2
  have hα2 : α < 2 := by dsimp [α]; linarith only [hgap.1]
  have hmargin : 2-α ≤ q+1 := by
    change 2-b0alpha n ≤ b0c n^2+1
    dsimp only [b0alpha]
    nlinarith only [hqlo,sq_nonneg (b0c n^2)]
  obtain ⟨U,hU,hU₁,δ,hδ,hδ₁,Cω,hCω,ray⟩ :=
    RrChainE.rm61omega_uniformSourceRows hA hB hc hα0 hα2 hmargin
  have hη₁ : η ≤ 1 := by linarith only [hη.2,hgap.2]
  have hηGap : η ≤ (2-α)/2 := by linarith only [hη.2,hgap.1]
  obtain ⟨_,_,ray⟩ := ray η hη.1 hη₁ hηGap
  let Cη := Cω*(1+(Real.exp 1*η)⁻¹)
  have hηPos : 0 < η := hη.1
  have hCη : 0 < Cη := by dsimp [Cη]; positivity
  refine ⟨U,δ,Cω,Cη,hU,hU₁,hδ,hδ₁,hCω,hCη,?_⟩
  intro Λ a b ε D PT Ω r φ ΩT rT φT ha hab hb hε hSol hT hLine hSize hDiff hR hΩ
  have hLog := ray Λ a b ε D PT Ω r φ ΩT rT φT ha hab hb hε.1 hε.2 hSol hT
    (fun u hu => (hLine u hu).1) (fun u hu => (hLine u hu).2) (fun u hu => by
      obtain ⟨hr,hru,hφ⟩ := hSize u hu
      refine ⟨hr,?_,hφ⟩
      rwa [show -partialU D r (u,0)-1/2 = -(partialU D r (u,0)+1/2) by ring,abs_neg])
    (fun u hu => by
      have h := (hDiff u hu).1
      simp only [Gt36.bondiGammabar, ← mul_sub, abs_mul] at h
      norm_num at h
      linarith only [h, abs_nonneg (partialU PT rT (u,0)-partialU D r (u,0))])
    (fun u hu => (hDiff u hu).2) hR (by
      rw [hΩ]
      congr 2
      ring)
  intro u hu
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hAbs : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [ha,hu.1,hU₁]
  refine ⟨(hLog u hu).1,?_⟩
  have hNonneg : 0 ≤ Cω*ε*(1+Real.log (1/|u|)) :=
    (abs_nonneg _).trans (hLog u hu).1
  have hPower :=
    RrChainE.rm61omega_logPower hCω.le hη.1 _ _ _ (abs_pos.mpr hu0.ne) hAbs hε.1
      (by exact abs_of_nonneg hNonneg |>.le)
  rw [abs_of_nonneg hNonneg] at hPower
  exact hPower

end CriticalCollapse.Cond
