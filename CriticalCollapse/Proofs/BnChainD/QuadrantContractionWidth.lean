module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.Bnc04d.Radius
public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.AxcEU2.ConstantScope
public import CriticalCollapse.Proofs.Ready141.Axc2bConstants
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Bnc04b Bnc04d GtCt14 Bnc181

/-- Graph node BNC09-06, normalized vertex.
The centre conditions in BN-05 give both signed radius slopes on the
closed corner rectangle. -/
theorem bnc0906_quadrant_vertex_of_centre {k : ℕ} {Λ a c X η : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hη : 0 < η)
    (hleft : a+η ≤ c) (hright : c+η ≤ X)
    (hs : IsDoubleNullSolution k Λ (bnc04Domain a c X) Ω r φ)
    (hcentre : ∀ p ∈ bnc04Domain a c X ∩ centerLine,
      r p = 0 ∧ Ω p = 1 ∧ partialV (bnc04Domain a c X) r p = 1/2 ∧
        hawkingMass Λ (bnc04Domain a c X) Ω r p = 0) :
    r (c,c) = 0 ∧ partialU (bncQuadrant c η) r (c,c) = -(1/2) ∧
      partialV (bncQuadrant c η) r (c,c) = 1/2 := by
  let D := bnc04Domain a c X
  let Q := bncQuadrant c η
  have hsub : Q ⊆ D := by
    intro p hp
    exact ⟨by linarith [hp.1.1],hp.1.2,hp.1.2.trans hp.2.1,hp.2.2.trans hright⟩
  have hz : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  obtain ⟨hr,hΩ,hV,hm⟩ := hcentre _ ⟨hsub hz,rfl⟩
  have hU : partialU D r (c,c) = -(1/2) := by
    dsimp only [D]
    rw [hawkingMass,hΩ,hr,hV] at hm
    norm_num at hm
    linarith
  have hq := (bnc0904_closed_calculus c hη).1
  have hd := hs.2.2.2.1.differentiableOn (by simp) _ (hsub hz)
  exact ⟨hr,(Model2.partialU_subset hsub hq hz hd).trans hU,
    (Model2.partialV_subset hsub hq hz hd).trans hV⟩

/-- Graph node BNC09-06, AXC2b width.
With the common BNC09-03 radius bound, the two vertex slopes give a
single smaller width on which the AXC2b quantitative hypothesis
holds. The width is independent of the particular family member. -/
theorem bnc0906_axc2b_corner_width {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ d ∈ Ioc 0 η,
      (1:ℝ)/4 ≤ 49/100 ∧
      Ready141.gtCtAxc2bFlatFactor*((51/100 : ℝ)/(49/100))^3 ≤ 1/2 ∧
      ∀ c (r : ℝ × ℝ → ℝ),
        ContDiffOn ℝ 3 r (bncQuadrant c η) →
        JetDist 3 (bncQuadrant c η) r (fun _ => 0) C →
        r (c,c) = 0 → partialU (bncQuadrant c η) r (c,c) = -(1/2) →
        partialV (bncQuadrant c η) r (c,c) = 1/2 →
        ∀ ℓ ∈ Ioc 0 d, CornerGeometry c ℓ r (49/100) (51/100) := by
  let d := min η (1/(200*(C+1)))
  have hden : 0 < 200*(C+1) := by positivity
  have hd : d ∈ Ioc 0 η :=
    ⟨lt_min hη (one_div_pos.mpr hden),min_le_left _ _⟩
  have hprod : 2*C*d ≤ 1/100 := by
    have hmul := (le_div_iff₀ hden).mp (min_le_right η (1/(200*(C+1))))
    nlinarith [mul_nonneg hd.1.le (show (0:ℝ) ≤ 200 by norm_num)]
  refine ⟨d,hd,by norm_num,?_,?_⟩
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs' : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hi : (2:ℝ)/3 ≤ 1/Real.sqrt 2 := (le_div_iff₀ hs).mpr (by linarith)
    unfold Ready141.gtCtAxc2bFlatFactor
    calc
      _ ≤ (1/3 : ℝ)*((51/100 : ℝ)/(49/100))^3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by norm_num
  intro c r hr hb hz hU hV ℓ hℓ
  let Q := bncQuadrant c η
  let S := bncQuadrant c ℓ
  have hℓη := hℓ.2.trans hd.2
  have hsub : S ⊆ Q := fun p hp =>
    ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hq := (bnc0904_closed_calculus c hη).1
  have hs := (bnc0904_closed_calculus c hℓ.1).1
  have hconv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hcorner : (c,c) ∈ Q := ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hbound {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Q)
      (bg : JetDist 1 Q g (fun _ => 0) C) (p : ℝ × ℝ) (hp : p ∈ S) :
      |g p - g (c,c)| ≤ 1/100 := by
    have hh := bnc05_first_jet_lipschitz hconv hC hg bg p (hsub hp) (c,c) hcorner
    have hpdist : dist p (c,c) ≤ ℓ := by
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
      exact ⟨abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2,hℓ.1]⟩,
        abs_le.mpr ⟨by linarith [hp.2.1,hℓ.1],by linarith [hp.2.2]⟩⟩
    rw [Real.dist_eq] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hpdist.trans hℓ.2) (by positivity)).trans hprod)
  refine ⟨hr.mono hsub,hz,by norm_num,?_⟩
  intro p hp
  have hbU : JetDist 1 Q (partialU Q r) (fun _ => 0) C := by
    simpa [Loc4b.pd] using (hb.pd_zero true).lower
  have hbV : JetDist 1 Q (partialV Q r) (fun _ => 0) C := by
    simpa [Loc4b.pd] using (hb.pd_zero false).lower
  have hu := abs_le.mp (hbound ((Calc.contDiffOn_partialU hq hr).of_le (by norm_num)) hbU p hp)
  have hv := abs_le.mp (hbound ((Calc.contDiffOn_partialV hq hr).of_le (by norm_num)) hbV p hp)
  change partialU Q r (c,c) = _ at hU
  change partialV Q r (c,c) = _ at hV
  rw [hU] at hu
  rw [hV] at hv
  have hder := hr.differentiableOn (by norm_num) p (hsub hp)
  change _ ≤ -partialU S r p ∧ -partialU S r p ≤ _ ∧ _ ≤ partialV S r p ∧ partialV S r p ≤ _
  rw [Model2.partialU_subset hsub hs hp hder,Model2.partialV_subset hsub hs hp hder]
  exact ⟨by linarith [hu.2],by linarith [hu.1],by linarith [hv.1],by linarith [hv.2]⟩

/-- Graph node BNC09-06, common analytic width.
The normalized radius slopes give the AXC uniqueness and AXC2b estimates
on one width selected from the common jet bound before the sequence. -/
theorem bnc0906_common_quadrant_width {Λ η C : ℝ} (hΛ : Λ < 0)
    (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ d ∈ Ioc 0 η,
      d ≤ AxcEU2.analyticCutoff (1/2) (1/2) (max 1 C) |Λ| (max 1 C)
        (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C) ∧
      (1:ℝ)/4 ≤ 49/100 ∧
      Ready141.gtCtAxc2bFlatFactor*((51/100 : ℝ)/(49/100))^3 ≤ 1/2 ∧
      ∀ c (r : ℝ × ℝ → ℝ),
        ContDiffOn ℝ 3 r (bncQuadrant c η) →
        JetDist 3 (bncQuadrant c η) r (fun _ => 0) C →
        r (c,c) = 0 → partialU (bncQuadrant c η) r (c,c) = -(1/2) →
        partialV (bncQuadrant c η) r (c,c) = 1/2 →
        ∀ ℓ ∈ Ioc 0 d, CornerGeometry c ℓ r (49/100) (51/100) := by
  obtain ⟨e,he,hm,hsmall,hgeo⟩ := bnc0906_axc2b_corner_width hη hC
  let N := max (1:ℝ) C
  let G := |Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C
  let q := AxcEU2.analyticCutoff (1/2) (1/2) N |Λ| N G
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hΛ' : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hG : 0 < G := by dsimp [G]; positivity
  have hq : 0 < q :=
    AxcEU2.analyticCutoff_pos (by norm_num) (by norm_num) hN hΛ' hN hG
  exact ⟨min e q,⟨lt_min he.1 hq,(min_le_left _ _).trans he.2⟩,
    min_le_right _ _,hm,hsmall,
    fun c r hr hb hz hU hV ℓ hℓ => hgeo c r hr hb hz hU hV ℓ
      ⟨hℓ.1,hℓ.2.trans (min_le_left _ _)⟩⟩

end CriticalCollapse.BnChainD
