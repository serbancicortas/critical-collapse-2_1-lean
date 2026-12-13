module

public import CriticalCollapse.Proofs.Rij276.ScalarFirst
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull

/-- Graph node RR-63A-C1, source majorant in clause 6.6
(RR-63A-CLOSE L229–244): the actual nonnegative lapse forcing majorant
is bounded by the three explicit kernels. The harmless lapse coefficient
3/2 follows from the proved preliminary comparison Omega²<=3X^{c²}. -/
theorem rr63aC1_lapseForcingBound {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    let δ := (1-c^2)*(3+2*c^2)/2
    let Cw := Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1)
    let Cu := 2*radiusConstant Λ (c^2)/(1-c^2)+8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    let Cv := 8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    let a := 2*radiusConstant Λ (c^2)*(1+Cu)+(3/2)*|Λ|
    let b := (1+Cu)*Cv
    ∀ p ∈ D,
      |partialU D φ p*partialV D f p|+|partialV D (phi c) p*partialU D f p|+(|Λ|/2)*Ω p ≤
        a*(|p.1|/|p.2|)^(c^2)+b*|p.1|^(δ-1)+Cu*(|p.1|^δ*|p.1*p.2|^(-(1:ℝ)/2)) := by
  intro D f δ Cw Cu Cv a b
  have hC : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hCu : 0 ≤ Cu := by dsimp [Cu,Cw]; positivity
  have hCv : 0 ≤ Cv := by dsimp [Cv,Cw]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hφG : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c],by nlinarith [sq_nonneg c]⟩
  have H := rr63aC1_scalarFirst hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hgeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hg := riaEs_background_weights hcabs (hD0 hp)
  have eGU := Model2.partialU_subset hD0 hs.2.1 hp (hφG.differentiableOn (by norm_num) p (hD0 hp))
  have eGV := Model2.partialV_subset hD0 hs.2.1 hp (hφG.differentiableOn (by norm_num) p (hD0 hp))
  have hpow : |p.1|^δ ≤ |p.1|⁻¹ := by
    have h1 : |p.1|^δ ≤ 1 := Real.rpow_le_one (abs_nonneg _) (hgeo p hp).2.2.1 hδ
    have h2 : 1 ≤ |p.1|⁻¹ := (one_le_inv₀ hU).2 (hgeo p hp).2.2.1
    exact h1.trans h2
  have hφu : |partialU D φ p| ≤ (1+Cu)/|p.1| := by
    have eu := partialU_sub (hs.2.1 p hp) (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp)
      (hG.2.2.2.2.1.differentiableOn (by norm_num) p hp)
    have he : partialU D φ p = partialU D f p+partialU D (phi c) p := by linarith only [eu]
    rw [he]
    have ha := abs_add_le (partialU D f p) (partialU D (phi c) p)
    have hb := mul_le_mul_of_nonneg_left hpow hCu
    rw [eGU] at ha
    have hh := (H p hp).1
    change |partialU D f p| ≤ Cu*|p.1|^δ at hh
    rw [eGU]
    calc
      _ ≤ Cu*|p.1|⁻¹+|p.1|⁻¹ := by linarith only [ha,hb,hh,hg.1]
      _ = _ := by ring
  have hfirst := mul_le_mul hφu (H p hp).2 (abs_nonneg _) (by positivity : 0 ≤ (1+Cu)/|p.1|)
  have hsecond := mul_le_mul (by simpa only [eGV] using hg.2.1) (H p hp).1 (abs_nonneg _) (by positivity : 0 ≤ |p.1*p.2|^(-(1:ℝ)/2))
  have hthird := mul_le_mul_of_nonneg_left (hgeo p hp).2.2.2.2.2.1 (show 0 ≤ |Λ|/2 by positivity)
  rw [abs_mul,abs_mul,eGV]
  have hh := add_le_add (add_le_add hfirst hsecond) hthird
  refine hh.trans_eq ?_
  change (1+Cu)/|p.1| *(2*radiusConstant Λ (c^2)*|p.1| *(|p.1|/|p.2|)^(c^2)+Cv*|p.1|^δ) +
    |p.1*p.2|^(-(1:ℝ)/2)*(Cu*|p.1|^δ)+(|Λ|/2)*(3*(|p.1|/|p.2|)^(c^2)) = _
  dsimp only [a,b]
  rw [Real.rpow_sub_one hU.ne']
  field_simp
  ring

end CriticalCollapse.Rij276
