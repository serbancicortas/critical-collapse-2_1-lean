module

public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.Upg277.InteriorSmoothInverse

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set
open scoped ContDiff

/-- Graph node H4-AREA#interior-smooth, native area chart (H4-CHECK
L44–49,271): a smooth centre-data solution has smooth area data on its
entire native radius image. The image includes radius zero and is the
union of the closed intervals ending at every negative native cutoff.
This helper uses source solution carriers; it assumes no area regularity. -/
theorem h4Area_native_smooth {Λ c uin u ε : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uin 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (B0.b0D uin) Ω r φ)
    (hdata : HasCenterData (B0.b0D uin) (phiCenterLog c) Ω r φ)
    (hsm : ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧
      ContDiffOn ℝ ∞ r (B0.b0D uin) ∧ ContDiffOn ℝ ∞ φ (B0.b0D uin)) :
    let R := fun v => r (u,v)
    let J := Ico u 0
    let f := fun ρ => (1-ε)*φ (u,Function.invFunOn R J ρ)
    (∀ p ∈ B0.b0D uin,
      partialV (B0.b0D uin) r p = 1/2+|Λ|/2*
        (∫ t in p.1..p.2, Ω (t,p.2)*r (t,p.2)) ∧
      1/2 ≤ partialV (B0.b0D uin) r p ∧ (p.2-p.1)/2 ≤ r p) ∧
    StrictMonoOn R J ∧
    (R '' J = ⋃ v ∈ J, Icc 0 (R v)) ∧
    ContDiffOn ℝ ∞ f (R '' J) ∧
    (∀ v ∈ J, ContDiffOn ℝ ∞ f (Icc 0 (R v))) ∧
    ContDiffWithinAt ℝ ∞ f (R '' J) 0 := by
  dsimp only
  have hΓr : ∀ t ∈ Ico uin 0, r (t,t) = 0 := by
    intro t ht
    exact (hdata.1 (t,t) ⟨ht.1,le_rfl,ht.2⟩).2.mpr rfl
  have hΓv : ∀ t ∈ Ico uin 0, partialV (B0.b0D uin) r (t,t) = 1/2 := by
    intro t ht
    exact (hdata.2 (t,t) ⟨ht.1,le_rfl,ht.2⟩ rfl).1
  have hmono := B0.b0Mono hΛ (hsol.2.2.2.1.of_le (by norm_num))
    hsol.2.2.2.2.2.1 (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1) hΓr hΓv
  have hmap : MapsTo (fun v => (u,v)) (Ico u 0) (B0.b0D uin) :=
    fun v hv => ⟨hu.1,hv.1,hv.2⟩
  have hr := hsm.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hφ := hsm.2.2.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hder : ∀ v ∈ Ico u 0,
      derivWithin (fun t => r (u,t)) (Ico u 0) v = partialV (B0.b0D uin) r (u,v) := by
    intro v hv
    exact (B0.hasDerivWithinAt_vslice
      (hsol.2.2.2.1.differentiableOn (by norm_num) (u,v) (hmap hv)) hmap).derivWithin
        (uniqueDiffOn_Ico u 0 v hv)
  have hpos : ∀ v ∈ Ico u 0, 0 < derivWithin (fun t => r (u,t)) (Ico u 0) v := by
    intro v hv
    rw [hder v hv]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hmono (u,v) (hmap hv)).2.1
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Ico hr.continuousOn hpos
  have hnt : (Ico u 0).Nontrivial := by
    refine ⟨u,⟨le_rfl,hu.2⟩,u/2,⟨by linarith [hu.2],by linarith [hu.2]⟩,?_⟩
    linarith [hu.2]
  have hinv := Upg277.h4Area_smooth_inverse ordConnected_Ico hnt hr hpos
  have himap := (surjOn_image (fun v => r (u,v)) (Ico u 0)).mapsTo_invFunOn
  have hf : ContDiffOn ℝ ∞
      (fun ρ => (1-ε)*φ (u,Function.invFunOn (fun v => r (u,v)) (Ico u 0) ρ))
      ((fun v => r (u,v)) '' Ico u 0) :=
    contDiffOn_const.mul (hφ.comp hinv himap)
  have hzero := hΓr u hu
  have himage : (fun v => r (u,v)) '' Ico u 0 = ⋃ v ∈ Ico u 0, Icc 0 (r (u,v)) := by
    ext ρ
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,⟨(hdata.1 (u,v) (hmap hv)).1,le_rfl⟩⟩⟩
    · intro hρ
      obtain ⟨v,hρ⟩ := mem_iUnion.mp hρ
      obtain ⟨hv,hρ⟩ := mem_iUnion.mp hρ
      have hsub : Icc u v ⊆ Ico u 0 := fun t ht => ⟨ht.1,ht.2.trans_lt hv.2⟩
      have hi := (hr.continuousOn.mono hsub).image_Icc_of_monotoneOn hv.1 (hm.monotoneOn.mono hsub)
      dsimp only [Function.comp_def,id_eq] at hi
      have hmρ : ρ ∈ (fun t => r (u,t)) '' Icc u v := by
        rw [hi,hzero]
        exact hρ
      exact image_mono hsub hmρ
  refine ⟨hmono,hm,himage,hf,?_,hf 0 ⟨u,⟨le_rfl,hu.2⟩,hzero⟩⟩
  intro v hv
  apply hf.mono
  rw [himage]
  exact subset_iUnion_of_subset v (subset_iUnion_of_subset hv Subset.rfl)

/-- Graph node H4-AREA#interior-smooth, actual native solution
(H4-CHECK L44–49,271; RII-MAIN-GAPS L288–290): instantiate the landed
RII-SM existence/uniqueness export, then derive monotonicity and the
smooth area chart including the centre from the equations. The threshold
is fixed before the cone and epsilon, and no background or smoothness
predecessor is assumed. The area interval is expressed as its exact
native radius image; identification with a chosen exterior endpoint is
a separate coordinate bridge. -/
theorem h4Area_native_actual (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uin ∈ Ico (-U) 0,
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (B0.b0D uin) Ω r φ ∧
        HasCenterData (B0.b0D uin) (phiCenterLog c) Ω r φ ∧
        (ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧ ContDiffOn ℝ ∞ r (B0.b0D uin) ∧
          ContDiffOn ℝ ∞ φ (B0.b0D uin)) ∧
        (∀ p ∈ B0.b0D uin, 0 < partialV (B0.b0D uin) r p) ∧
        ∀ ε : ℝ, 0 < ε → uin ≤ Elem.uEps ε →
          let u := Elem.uEps ε
          let R := fun v => r (u,v)
          let J := Ico u 0
          let f := fun ρ => (1-ε)*φ (u,Function.invFunOn R J ρ)
          StrictMonoOn R J ∧ (R '' J = ⋃ v ∈ J, Icc 0 (R v)) ∧
          ContDiffOn ℝ ∞ f (R '' J) ∧
          (∀ v ∈ J, ContDiffOn ℝ ∞ f (Icc 0 (R v))) ∧
          ContDiffWithinAt ℝ ∞ f (R '' J) 0 := by
  obtain ⟨U,hU,H⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uin huin
  obtain ⟨_,Ω,r,φ,hsol,hdata,_,hsm,_⟩ := H c hc uin huin
  have hu : uin ∈ Ico uin 0 := ⟨le_rfl,huin.2⟩
  have hnative := h4Area_native_smooth (ε := 0) hΛ hu hsol hdata hsm
  refine ⟨Ω,r,φ,hsol,hdata,hsm,?_,?_⟩
  · intro p hp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hnative.1 p hp).2.1
  · intro ε hε hcone
    exact (h4Area_native_smooth (ε := ε) hΛ ⟨hcone,Elem.uEps_neg hε⟩ hsol hdata hsm).2

/-- Graph node H4-AREA#interior-smooth, identification with any actual
source solution (H4-CHECK L44–49,271): the uniqueness clause of the full
landed RII-SM export transfers all three native smoothness conclusions
to every centre-data solution on the source domain. This gives positive
native radius derivative and smooth area data, including radius zero,
without an independent higher-order smoothness premise. -/
theorem h4Area_native_for_any_solution (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uin ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (B0.b0D uin) Ω r φ →
      HasCenterData (B0.b0D uin) (phiCenterLog c) Ω r φ →
      (ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧ ContDiffOn ℝ ∞ r (B0.b0D uin) ∧
        ContDiffOn ℝ ∞ φ (B0.b0D uin)) ∧
      (∀ p ∈ B0.b0D uin, 0 < partialV (B0.b0D uin) r p) ∧
      ∀ ε : ℝ, 0 < ε → uin ≤ Elem.uEps ε →
        let u := Elem.uEps ε
        let R := fun v => r (u,v)
        let J := Ico u 0
        let f := fun ρ => (1-ε)*φ (u,Function.invFunOn R J ρ)
        StrictMonoOn R J ∧ (R '' J = ⋃ v ∈ J, Icc 0 (R v)) ∧
        ContDiffOn ℝ ∞ f (R '' J) ∧
        (∀ v ∈ J, ContDiffOn ℝ ∞ f (Icc 0 (R v))) ∧
        ContDiffWithinAt ℝ ∞ f (R '' J) 0 := by
  obtain ⟨U,hU,H⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uin huin Ω r φ hsol hdata
  obtain ⟨_,Ω₀,r₀,φ₀,_,_,_,hsm,hunique⟩ := H c hc uin huin
  have heq := hunique Ω r φ hsol hdata
  have hs : ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧
      ContDiffOn ℝ ∞ r (B0.b0D uin) ∧ ContDiffOn ℝ ∞ φ (B0.b0D uin) :=
    ⟨hsm.1.congr (fun p hp => (heq.1 hp).symm),
      hsm.2.1.congr (fun p hp => (heq.2.1 hp).symm),
      hsm.2.2.congr (fun p hp => (heq.2.2 hp).symm)⟩
  have hnative := h4Area_native_smooth (ε := 0) hΛ
    (show uin ∈ Ico uin 0 from ⟨le_rfl,huin.2⟩) hsol hdata hs
  refine ⟨hs,?_,?_⟩
  · intro p hp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hnative.1 p hp).2.1
  · intro ε hε hcone
    exact (h4Area_native_smooth (ε := ε) hΛ ⟨hcone,Elem.uEps_neg hε⟩ hsol hdata hs).2

end CriticalCollapse.H4Glue
