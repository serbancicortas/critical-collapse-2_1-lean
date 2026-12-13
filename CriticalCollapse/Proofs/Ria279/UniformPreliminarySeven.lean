module

public import CriticalCollapse.Proofs.Ria279.UniformGeometryConstantsSeven
public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Riabc272.Comparisons

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
the preliminary comparisons and improved radius weights share one
uniform coefficient and cutoff on the compact parameter box. -/
theorem rr63aU_preliminary7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ P > 0, ∃ U > 0, ∀ C : ℝ, P ≤ C → ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      let _f := fun q => φ q-phi c q
      let γ := fun p => Ω p/partialV D r p
      let β := (2-c^2*(c^2+1))/2
      ∀ p ∈ D,
        |γ p-gamma c p| ≤ C*(|p.1|^β*|gamma c p|) ∧
        C⁻¹*|gamma c p| ≤ |γ p| ∧
        |γ p| ≤ C*|gamma c p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧
        r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
  obtain ⟨G,hG,U,hU,HG⟩ := rr63aU_geometryConstants7 hn hΛ
  let P := 4+Real.exp 1+G
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P,hP,U,hU,?_⟩
  intro C hPC c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f γ β
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  obtain ⟨hRC,_hEC,_hGC,hRK,hT⟩ := HG (c^2,K) hparam
  have hcut := huCut.trans hT
  have hC : 0 < C := hP.trans_le hPC
  have hC4 : 4 ≤ C := by dsimp only [P] at hPC; linarith only [hPC,Real.exp_pos 1,hG]
  have hC1 : 1 ≤ C := by linarith only [hC4]
  have hCG : G ≤ C := by dsimp only [P] at hPC; linarith only [hPC,Real.exp_pos 1,hG]
  have hCexp : Real.exp 1 ≤ C := by dsimp only [P] at hPC; linarith only [hPC,Real.exp_pos 1,hG]
  have hie : C⁻¹ ≤ (Real.exp 1)⁻¹ := (inv_le_inv₀ hC (Real.exp_pos 1)).2 hCexp
  have hi4 : C⁻¹ ≤ (1/4:ℝ) := by simpa using (inv_le_inv₀ hC (by norm_num : (0:ℝ)<4)).2 hC4
  have hR := riaBc_global_radius_errors hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hComp := riaBc_global_comparisons hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hBoot := riaBc_global_bootstrap hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hCond := riaBc_threshold_conditions hΛ hpar.1 hpar.2.1 hpar.2.2 (abs_nonneg uIn) hcut
  have hRCC := hRC.trans hCG
  have hRKC := hRK.trans hCG
  intro p hp
  have hp0 := regionK_subset_D0 hpar.2.2 hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp0.2
  have hrad := hR p hp
  have hr0 : 0 ≤ r p := by linarith only [hrad.2.2.2.2.1,hp0.1]
  have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp0.1
  have hco := hComp p hp
  have hγpos : 0 < γ p := div_pos (hs.2.2.2.2.2.1 p hp) (by linarith only [hrad.1])
  have hGp : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hw := (Real.rpow_le_rpow (abs_nonneg p.1)
    (show |p.1| ≤ |uIn| by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hp.1])
    (show 0 ≤ (2-c^2*(c^2+1))/2 by
      nlinarith [mul_nonneg (by linarith [hpar.2.1] : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)])).trans hCond.2.1
  have hLog := (hBoot p hp).2.1.trans (show (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ≤ 1/2 by linarith only [hw])
  have hGa := LocexRi184.preliminary_gamma hγpos hGp hLog (by norm_num : (1/2:ℝ) ≤ 1)
  have hdiff : 0 ≤ |p.1|-|p.2| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [hp0.1]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_of_pos hGp]
    exact hco.1.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hC1 (show 0 ≤ |p.1|^β*gamma c p by positivity)))
  · exact (mul_le_mul_of_nonneg_right hie (abs_nonneg _)).trans hGa.2.1
  · exact hGa.2.2.trans (mul_le_mul_of_nonneg_right hCexp (abs_nonneg _))
  · have hbound := hco.2.2.2.2.2.1
    have hweight : (p.2-p.1)/2*|p.1|^β ≤ C*(|p.1|^β*|p.2-p.1|) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hp0.1)]
      have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ C by linarith only [hC4])
        (show 0 ≤ |p.1|^β*(p.2-p.1) by positivity)
      nlinarith only [hh]
    exact hbound.trans hweight
  · have hh := hrad.2.2.2.2.1
    rw [abs_of_neg hu,abs_of_neg hv] at hdiff ⊢
    have hmul := mul_le_mul_of_nonneg_right hi4 hdiff
    nlinarith only [hh,hmul]
  · have hh := hrad.2.2.2.2.2.1
    have hmul := mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ C by linarith only [hC4]) hdiff
    rw [abs_of_neg hu,abs_of_neg hv] at hmul ⊢
    nlinarith only [hh,hmul]
  · exact hrad.2.2.2.2.2.2.1.trans (by gcongr)
  · exact hco.2.2.2.2.2.2.trans (by gcongr)
  · exact hrad.2.2.2.2.2.2.2.1.trans (by gcongr)
  · exact hrad.2.2.2.2.2.2.2.2.trans (by gcongr)

end CriticalCollapse.Ria279
