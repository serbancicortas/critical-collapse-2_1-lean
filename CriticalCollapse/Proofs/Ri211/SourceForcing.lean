module

public import CriticalCollapse.Proofs.Ri211.SourceGeometry
public import CriticalCollapse.Proofs.Ri211.EnergyErrors
public import CriticalCollapse.Proofs.Ri211.GammaWeights

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the Garfinkle scalar derivatives
have the two exact weights used in Step 2, and the incoming weight is bounded
by the outgoing one. All three constants are one. -/
theorem riaEs_background_weights {c : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialU D0 (phi c) p| ≤ |p.1|⁻¹ ∧
    |partialV D0 (phi c) p| ≤ |p.1*p.2|^(-(1:ℝ)/2) ∧
    |p.1|⁻¹ ≤ |p.1*p.2|^(-(1:ℝ)/2) := by
  have hg := GarfEight.garfEight_sourceBounds c hc hp
  have hu : 0 < |p.1| := abs_pos.mpr (hp.1.trans_lt hp.2).ne
  have hv : 0 < |p.2| := abs_pos.mpr hp.2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg (hp.1.trans_lt hp.2),abs_of_neg hp.2]
    linarith only [hp.1]
  refine ⟨by simpa only [Real.rpow_neg_one] using hg.1,hg.2.1,?_⟩
  have hbase : |p.1*p.2| ≤ |p.1|^2 := by rw [abs_mul]; nlinarith only [hu,hVU]
  have hh := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (mul_ne_zero (hp.1.trans_lt hp.2).ne hp.2.ne))
    hbase (by norm_num : -(1:ℝ)/2 ≤ 0)
  have he : (|p.1|^2)^(-(1:ℝ)/2) = |p.1|⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_mul hu.le]
    norm_num [Real.rpow_neg_one]
  rw [he] at hh
  exact hh

/-- Graph node RIA-ES: complete pointwise
majorants for both actual source errors on a b-past centre solution. The
H-r and epsilon_K hypotheses are verbatim source quantities; all logarithmic
radius bounds and all geometric comparisons are proved internally. -/
theorem riaEs_source_forcing {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    let f := fun q => φ q-phi c q
    ∀ p ∈ G, p.1 < p.2 →
      |riaErrorI G r f p| ≤ 2*C*r p*(|p.1|/|p.2|)^(c^2)*
        ((partialU G f p)^2+(partialV G f p)^2) ∧
      |riaErrorII G r f c p| ≤
        4*C*(r p*(|p.1|/|p.2|)^(c^2)*|p.1*p.2|^(-(1:ℝ)/2))*|partialU G f p|+
        2*C*(r p*(|p.1|/|p.2|)^(c^2)/|p.1|+|p.1| *|p.1*p.2|^(-(1:ℝ)/2))*|partialV G f p| := by
  intro f p hpG hlt
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr p hpG
  have hD0 : G ⊆ D0 := by
    intro q hqG
    have hqR := hregion hqG
    exact ⟨hqR.2.2.1,hqR.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hqR.2.1.ne) _)))⟩
  have hp0 := hD0 hpG
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hR : 0 < radius p := (garfExact_radius_sign hp0).2.1.mpr hlt
  have hr : 0 < r p := by linarith only [hGeo.2.2.2.2.1,hlt]
  have hrR : r p ≤ 2*radius p := by
    dsimp [radius]
    linarith only [hGeo.2.2.2.2.2,hlt]
  have hQ : |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) :=
    (hq p hpG).trans (by
      have hh := mul_le_mul_of_nonneg_left (min_le_left
        ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) hC0
      simpa only [mul_assoc] using hh)
  refine ⟨riaEs_errorI_pointwise hr hC0 (Real.rpow_nonneg (by positivity) _) (hp p hpG) hQ,?_⟩
  have hlog := riaEs_logRadius_scalar hr hR hrR hC0 (Real.rpow_nonneg (by positivity) _) hU.le
    (hp p hpG) (hq p hpG) (hrr p hpG)
  have hrd := hs.2.2.2.1.differentiableOn (by norm_num) p hpG
  have hrgD0 := ((garfExact_smooth c).1.of_le (by norm_num) : ContDiffOn ℝ 2 radius D0)
  have hrg := (hrgD0.mono hD0).differentiableOn (by norm_num) p hpG
  have eU := Model2.partialU_subset hD0 hs.2.1 hpG (hrgD0.differentiableOn (by norm_num) p hp0)
  have eV := Model2.partialV_subset hD0 hs.2.1 hpG (hrgD0.differentiableOn (by norm_num) p hp0)
  have hLU : partialU G (fun q => Real.log (r q)) p-partialU G (fun q => Real.log (radius q)) p =
      partialU G r p/r p+(1/2)/radius p := by
    rw [GT03.partialU_log (hs.2.1 p hpG) hrd hr.ne',GT03.partialU_log (hs.2.1 p hpG) hrg hR.ne',
      eU,((garfExact_radius_jet p).partials hp0).1]
    ring
  have hLV : partialV G (fun q => Real.log (r q)) p-partialV G (fun q => Real.log (radius q)) p =
      partialV G r p/r p-(1/2)/radius p := by
    rw [GT03.partialV_log (hs.2.1 p hpG) hrd hr.ne',GT03.partialV_log (hs.2.1 p hpG) hrg hR.ne',
      eV,((garfExact_radius_jet p).partials hp0).2]
    ring
  have hφG : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have eφU := Model2.partialU_subset hD0 hs.2.1 hpG (hφG.differentiableOn (by norm_num) p hp0)
  have eφV := Model2.partialV_subset hD0 hs.2.1 hpG (hφG.differentiableOn (by norm_num) p hp0)
  have hcAbs : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc1,sq_nonneg (c-1),sq_nonneg (c+1)]
  have hg := riaEs_background_weights hcAbs hp0
  have hH : 0 ≤ |p.1*p.2|^(-(1:ℝ)/2) := Real.rpow_nonneg (abs_nonneg _) _
  have hh := riaEs_errorII_pointwise (a := partialU G f p) (b := partialV G f p) hr.le hC0 (Real.rpow_nonneg (by positivity) _) hU hH hg.2.2 hg.1 hg.2.1 hlog.1 hlog.2
  simpa only [riaErrorII,hLU,hLV,eφU,eφV] using hh

end CriticalCollapse.Ri211
