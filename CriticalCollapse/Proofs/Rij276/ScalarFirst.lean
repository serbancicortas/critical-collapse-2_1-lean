module

public import CriticalCollapse.Proofs.Rij276.WeightedDerivatives

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull CentreExt LocRi191

/-- Graph node RR-63A-C1, clause 6.5 (RR-63A-CLOSE L224–227):
recover a scalar derivative from its weighted product derivative, with
the C0 error bounded by sqrt(C_E) times the source power. -/
theorem weighted_to_scalar_bound {R S E H rd f z w V : ℝ}
    (hS : 0 < S) (hSq : S^2 = R) (_hE : 0 ≤ E) (_hH : 0 ≤ H)
    (hrd : |rd| ≤ 3/4) (hf : |f| ≤ 2*E*R*H)
    (hw : w = S*z+rd*f/(2*S)) (hwb : |w| ≤ S*V) : |z| ≤ V+E*H := by
  have hcorr : |rd*f/(2*S)| ≤ E*S*H := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*S)]
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    calc
      _ ≤ 1*(2*E*R*H) := mul_le_mul (hrd.trans (by norm_num)) hf (abs_nonneg _) zero_le_one
      _ = (E*S*H)*(2*S) := by rw [← hSq]; ring
  have hsub : S*z = w-rd*f/(2*S) := by linarith only [hw]
  have hab := abs_sub w (rd*f/(2*S))
  rw [← hsub,abs_mul,abs_of_pos hS] at hab
  have hh : S*|z| ≤ S*(V+E*H) := by nlinarith only [hab,hcorr,hwb]
  exact le_of_mul_le_mul_left hh hS

/-- Graph node RR-63A-C1, clause 6.5 (RR-63A-CLOSE L224–227;
arXiv v1 L.1199): both actual scalar error derivatives satisfy the explicit
C1 weights on all of Region I, including Gamma. The coefficient
2 C_0/(1-c²) is <=4n C_0 on the parameter box. -/
theorem rr63aC1_scalarFirst {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let Cw := Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1)
    let Cu := 2*radiusConstant Λ (c^2)/(1-c^2)+8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    let Cv := 8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    ∀ p ∈ regionK (c^2) K uIn,
      |partialU (regionK (c^2) K uIn) (fun q => φ q-phi c q) p| ≤ Cu*|p.1|^δ ∧
      |partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q) p| ≤
        2*radiusConstant Λ (c^2)*|p.1| *(|p.1|/|p.2|)^(c^2)+Cv*|p.1|^δ := by
  intro δ Cw Cu Cv
  let D := regionK (c^2) K uIn
  let f := fun q => φ q-phi c q
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    ((((garfExact_smooth c).2.of_le (by norm_num)) : ContDiffOn ℝ 2 (phi c) D0).mono (regionK_subset_D0 hK))
  have hr : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hgeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hC : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hcoef : 0 ≤ 2*radiusConstant Λ (c^2)/(1-c^2) := by positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg (c^2-3/4)]
  intro p hp
  by_cases he : p.1 = p.2
  · have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
    obtain ⟨a,b,hab,hpT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hp
    have hz := riaIe_source_centre hab hs hdata (regionK_subset_D0 hK) hT
    have ht : p.1 ∈ Icc a b := ⟨hpT.1,by linarith only [hpT.2.2,he]⟩
    have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hu0 : partialU D f p = 0 := by rw [ep]; exact (hz p.1 ht).2.2.2.1
    have hv0 : partialV D f p = 0 := by rw [ep]; exact (hz p.1 ht).2.2.2.2
    change |partialU D f p| ≤ _ ∧ |partialV D f p| ≤ _
    rw [hu0,hv0,abs_zero]
    constructor <;> dsimp [Cu,Cv,Cw] <;> positivity
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 he
    have hrp := hpos p hp hlt
    have hS := Real.sqrt_pos.mpr hrp
    have hsq := Real.sq_sqrt hrp.le
    have hC0 := (rr63aC1_c0 hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp).2
    obtain ⟨wv,wu⟩ := rr63aC1_weightedDerivatives hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp hlt
    have eu := sqrtProduct_partialU hs.2.1 hr (hf.of_le (by norm_num)) hp
      (fun hz => (hrp.ne' hz).elim)
    have ev := sqrtProduct_partialV hs.2.1 hr (hf.of_le (by norm_num)) hp
      (fun hz => (hrp.ne' hz).elim)
    have hupow : |p.1| ≤ |p.1|^δ := Real.self_le_rpow_of_le_one (abs_nonneg _) (hgeo p hp).2.2.1 hδ1
    have wu' : |partialU D (weightedScalar r φ c) p| ≤
        Real.sqrt (r p)*((2*radiusConstant Λ (c^2)/(1-c^2)+8*Cw)*|p.1|^δ) := by
      have hm := mul_le_mul_of_nonneg_left hupow (mul_nonneg hcoef (Real.sqrt_nonneg (r p)))
      change |partialU D (weightedScalar r φ c) p| ≤
        (2*radiusConstant Λ (c^2)/(1-c^2))*Real.sqrt (r p)*|p.1|+8*Cw*Real.sqrt (r p)*|p.1|^δ at wu
      nlinarith only [wu,hm]
    have wv' : |partialV D (weightedScalar r φ c) p| ≤
        Real.sqrt (r p)*(2*radiusConstant Λ (c^2)*|p.1| *(|p.1|/|p.2|)^(c^2)+8*Cw*|p.1|^δ) := by
      convert wv using 1; ring
    have hu := weighted_to_scalar_bound hS hsq (Real.sqrt_nonneg _) (by positivity)
      (hgeo p hp).2.2.2.1 hC0 eu wu'
    have hv := weighted_to_scalar_bound hS hsq (Real.sqrt_nonneg _) (by positivity)
      (hgeo p hp).2.2.2.2.1 hC0 ev wv'
    constructor
    · convert hu using 1; dsimp [Cu]; ring
    · convert hv using 1; dsimp [Cv]; ring

end CriticalCollapse.Rij276
