module

public import CriticalCollapse.Proofs.Ria279.UniformGeometryConstantsSeven
public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Riabc272.Comparisons

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
the final scalar energy, log-gamma and lapse/gamma comparisons have
one common uniform coefficient and cutoff on the compact box. -/
theorem rr63aU_energy7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ P > 0, ∃ U > 0, ∀ C : ℝ, P ≤ C → ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let γ := fun p => Ω p/partialV D r p
      let _β := (2-c^2*(c^2+1))/2
      ∀ p ∈ D,
        energy D f p ≤ C*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
        |Real.log (γ p)-Real.log (gamma c p)| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧
        Ω p ≤ C*(|p.1|/|p.2|)^(c^2) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ γ p ∧
        γ p ≤ C*(|p.1|/|p.2|)^(c^2) := by
  obtain ⟨G,hG,U,hU,HG⟩ := rr63aU_geometryConstants7 hn hΛ
  let m := (1/4:ℝ)*Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-(2:ℝ))
  let M := 2*Real.exp (1/2)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  let P := 1+G+M+m⁻¹
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P,hP,U,hU,?_⟩
  intro C hPC c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f γ β
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  obtain ⟨_hRC,hEC,hGC,_hRK,hT⟩ := HG (c^2,K) hparam
  have hcut := huCut.trans hT
  have hC : 0 < C := hP.trans_le hPC
  have hCG : G ≤ C := by dsimp only [P] at hPC; have := inv_pos.mpr hm; linarith only [hPC,hG,hM,this]
  have hCM : M ≤ C := by dsimp only [P] at hPC; have := inv_pos.mpr hm; linarith only [hPC,hG,hM,this]
  have hCi : m⁻¹ ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hG,hM]
  have him : C⁻¹ ≤ m := (inv_le_comm₀ hC hm).2 hCi
  have hECC := hEC.trans hCG
  have hGCC := hGC.trans hCG
  have hEnergy := riaBc_global_bounds hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hGamma := riaBc_global_gamma hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hComp := riaBc_global_comparisons hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hpow : (4:ℝ)^(-(2:ℝ)) ≤ (4:ℝ)^(-2*c^2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hpar.2.1])
  have hlow : m ≤ (1/4:ℝ)*Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2) := by
    dsimp only [m]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  intro p hp
  have hr0 : 0 ≤ r p := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep,(hcentre p.1 (ep ▸ hp)).1]
    · exact (hpos p hp (lt_of_le_of_ne hp.2.2.1 he)).le
  have hco := hComp p hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (hEnergy p hp).2.1.trans (by gcongr)
  · exact (hGamma p hp).trans (by gcongr)
  · exact (mul_le_mul_of_nonneg_right (him.trans hlow) (by positivity)).trans hco.2.2.2.1
  · have hh := hco.2.2.2.2.1
    have hcoef : (3/2:ℝ)*Real.exp (1/2) ≤ C := by dsimp only [M] at hCM; nlinarith only [hCM,Real.exp_pos (1/2)]
    exact hh.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  · have hh := hco.2.1
    have hl : C⁻¹ ≤ Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2) := by
      have hcoef : 0 ≤ Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2) := by positivity
      nlinarith only [him,hlow,hcoef]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans hh
  · exact hco.2.2.1.trans (mul_le_mul_of_nonneg_right hCM (by positivity))

end CriticalCollapse.Ria279
