module

public import CriticalCollapse.Proofs.Ria279.ClippedRootEight
public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.LocexRi184.Preliminary
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ria279 Ri211 Riabc272 NCData

/-- R63B-3, RR-63B-STEPS L149–150: integrating the logarithmic quotient
from the normalized centre bounds the A2 error by the absolute source bulk.
Only first derivatives of the quotient are integrated. -/
theorem r63b3_gammaFromBulk {G : Set (ℝ × ℝ)} {Λ c u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hG : G ⊆ D0)
    (hv : ∀ p ∈ G, 0 < partialV G r p) (huv : u ≤ v)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G) :
    let L := fun q => Real.log (Model2.renormLapse G Ω r q)-Real.log (gamma c q)
    |L (u,v)| ≤ ∫ t in u..v, |partialV G L (u,t)| := by
  intro L
  have hrV : ContDiffOn ℝ 1 (partialV G r) G :=
    contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
  have hΩ : ContDiffOn ℝ 1 Ω G := hs.2.2.1.of_le (by norm_num)
  have hγ : ContDiffOn ℝ 1 (Model2.renormLapse G Ω r) G :=
    hΩ.div hrV (fun p hp => (hv p hp).ne')
  have hγpos : ∀ p ∈ G, 0 < Model2.renormLapse G Ω r p :=
    fun p hp => div_pos (hs.2.2.2.2.2.1 p hp) (hv p hp)
  have hGar : ContDiffOn ℝ 1 (gamma c) D0 :=
    contDiffOn_const.mul
      ((garfExact_solution c 2 (by norm_num)).2.2.1.of_le (by norm_num) :
        ContDiffOn ℝ 1 (lapse c) D0)
  have hGarPos : ∀ p ∈ D0, 0 < gamma c p :=
    fun p _ => mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hL : ContDiffOn ℝ 1 L G :=
    (hγ.log (fun p hp => (hγpos p hp).ne')).sub
      ((hGar.log (fun p hp => (hGarPos p hp).ne')).mono hG)
  have hcentre := hseg u ⟨le_rfl,huv⟩
  have hcu := hdata.2 (u,u) hcentre rfl
  have hGc := (GarfProv.explicit_center c).2 (u,u) (hG hcentre) rfl
  have hL0 : L (u,u) = 0 := by
    dsimp only [L,Model2.renormLapse,gamma]
    rw [hcu.1,hcu.2.2.2.2.1,hGc.2.2.2.2.1]
    norm_num
  have hInt := Energy2.integral_partialV_segment (a := u) (b := v) (u := u) hs.2.1 hL
    (by simpa only [uIcc_of_le huv] using hseg)
  rw [hL0,sub_zero] at hInt
  rw [← hInt]
  exact intervalIntegral.abs_integral_le_integral_abs huv

/-- R63B-3, RR-63B-STEPS L139–143: the preliminary gamma/radius rows
follow from A2 and A3 on an outgoing segment, with the one-quarter
smallness used in the proof. The lapse comparison uses no lapse jet. -/
theorem r63b3_preliminarySegment {G : Set (ℝ × ℝ)} {Λ c u v w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hcv : (u,v) ∈ D0)
    (hw : w ≤ 1/4) (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G)
    (hA2 : |Real.log (Ω (u,v)/partialV G r (u,v))-Real.log (gamma c (u,v))| ≤ w)
    (hA3 : ∀ t ∈ Icc u v, |partialV G r (u,t)-1/2| ≤ w) :
    let γ := Ω (u,v)/partialV G r (u,v)
    (1/4 : ℝ) ≤ partialV G r (u,v) ∧ partialV G r (u,v) ≤ 3/4 ∧
    (v-u)/4 ≤ r (u,v) ∧ r (u,v) ≤ 3*(v-u)/4 ∧
    |r (u,v)-(v-u)/2| ≤ w*(v-u) ∧
    Ω (u,v) = γ*partialV G r (u,v) ∧
    Real.exp (-1)*gamma c (u,v) ≤ γ ∧ γ ≤ Real.exp 1*gamma c (u,v) ∧
    Ω (u,v) ≤ 6*(|u|/|v|)^(c^2) := by
  intro γ
  have huv : u ≤ v := hcv.1
  have hp := hseg v ⟨huv,le_rfl⟩
  have hz := (hdata.1 (u,u) (hseg u ⟨le_rfl,huv⟩)).2.mpr rfl
  have hr := LocexRi184.preliminary_radius huv (hs.2.2.2.1.of_le (by norm_num)) hseg hz hA3
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hr
  have hr' := abs_le.mp (hr.trans (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr huv)))
  have hp' := abs_le.mp ((hA3 v ⟨huv,le_rfl⟩).trans hw)
  have hpL : 1/4 ≤ partialV G r (u,v) := by linarith only [hp'.1]
  have hpH : partialV G r (u,v) ≤ 3/4 := by linarith only [hp'.2]
  have hpPos : 0 < partialV G r (u,v) := by linarith only [hpL]
  have hγpos : 0 < γ := div_pos (hs.2.2.2.2.2.1 (u,v) hp) hpPos
  have hGp : 0 < gamma c (u,v) := mul_pos (by norm_num) (garfExact_lapse_pos c (u,v)).1
  have hcmp := (LocexRi184.preliminary_gamma hγpos hGp hA2 (hw.trans (by norm_num))).2
  rw [abs_of_pos hγpos,abs_of_pos hGp,← Real.exp_neg] at hcmp
  have hprod : Ω (u,v) = γ*partialV G r (u,v) := by
    dsimp [γ]
    field_simp
  have hγG : gamma c (u,v) ≤ 2*(|u|/|v|)^(c^2) := by
    have h := (GarfEight.garfEight_lapseSize c hcv).2.2.1
    change lapse c (u,v) ≤ (|u|/|v|)^(c^2) at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hγW := hcmp.2.trans (mul_le_mul_of_nonneg_left hγG (Real.exp_pos _).le)
  have hΩW := mul_le_mul hγW hpH hpPos.le
    (show 0 ≤ Real.exp 1*(2*(|u|/|v|)^(c^2)) by positivity)
  have hW := mul_le_mul_of_nonneg_right (Real.exp_one_lt_three.le.trans (by norm_num : (3:ℝ) ≤ 4))
    (show 0 ≤ (|u|/|v|)^(c^2) by positivity)
  refine ⟨hpL,hpH,by linarith only [hr'.1],by linarith only [hr'.2],hr,hprod,hcmp.1,hcmp.2,?_⟩
  rw [hprod]
  linarith only [hΩW,hW]

/-- R63B-3, RR-63B-STEPS L149–150: a common cutoff yields the sharper
gamma power and the A2 half-improvement on each available clipped past.
The radius and A1 premises are the bootstrap inputs at this proof step.
The solution domain may be larger than that past. -/
theorem r63b3_clippedA2Improve {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C ≥ 3, ∃ Q > 0, ∃ U > 0, U ≤ 1 ∧
      (∀ p ∈ campaignParameters n Λ, 2^60*radiusConstant Λ p.1 ≤ C) ∧
      ∀ c K uIn : ℝ, (c^2,K) ∈ campaignParameters n Λ →
      uIn < 0 → |uIn| ≤ U →
      ∀ {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 2 Λ G Ω r φ → HasCenterData G (phiCenterLog c) Ω r φ →
        G ⊆ D0 → (∀ p ∈ G, 1/4 ≤ partialV G r p) →
        ∀ p ∈ regionK (c^2) K uIn, ∀ seam, p.1 ≤ seam →
        let T := clippedDelta7 p.1 p.2 seam
        let f := fun q => φ q-phi c q
        let δ := (1-c^2)*(3+2*c^2)/2
        T ⊆ G →
        (∀ q ∈ T, |partialV G r q-1/2| ≤ C*((r q)^2*(|q.1|/|q.2|)^(c^2))) →
        (∀ q ∈ T, |partialU G r q+1/2| ≤ C*min ((r q)^2*(|q.1|/|q.2|)^(c^2)) (r q*|q.1|)) →
        (∀ q ∈ T, |r q-radius q| ≤ C*min ((r q)^3*(|q.1|/|q.2|)^(c^2)) ((r q)^2*|q.1|)) →
        clippedEnergy7 G f p.1 p.2 seam ≤ r p*|p.1|^δ →
          |Real.log (Ω p/partialV G r p)-Real.log (gamma c p)| ≤ Q*|p.1|^(2-alphaC c) ∧
          |Real.log (Ω p/partialV G r p)-Real.log (gamma c p)| ≤ (1/2)*|p.1|^((2-alphaC c)/2) := by
  obtain ⟨C0,hC0,Q,hQ,U,hU,hU1,H⟩ := r63b3srcClipped_constants8 hn hΛ
  let C := 2^60*C0
  have hC : 3 ≤ C := by dsimp only [C]; nlinarith only [hC0]
  have hCn : 0 ≤ C := by linarith only [hC]
  refine ⟨C,hC,Q,hQ,U,hU,hU1,?_,?_⟩
  · intro p hp
    exact mul_le_mul_of_nonneg_left (H p hp).1 (by positivity)
  intro c K uIn hpar huIn hu G Ω r φ hs hdata hD0 hpv p hp seam hseam T f δ hT hP hR hrr hA1
  have hparam := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hpar
  have hroot := Rij276.regionK_subset_D0 hparam.2.2 hp
  have habs : |p.1| ≤ U := by
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp.2.1,abs_of_neg huIn]
      exact neg_le_neg hp.1
    exact hle.trans hu
  have hweights := H (c^2,K) hpar
  have hsmall := hweights.2.2.2.2.2.2.2 |p.1| (abs_nonneg _) habs
  have hsmall' : C*|p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ 1/64 := by
    have h := mul_le_mul_of_nonneg_left (riaEs_region_weight (sq_nonneg c) hparam.2.2 hp) hCn
    have hcut := hsmall.1
    change C*(K^(-(c^2))*|p.1|^(2-alphaC c)) ≤ 1/64 at hcut
    simpa only [mul_assoc] using h.trans hcut
  have hboundary : K*|p.1|^(c^2+2) ≤ |p.2| := by
    rw [abs_of_neg hroot.2]
    linarith only [hp.2.2.2]
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hparam.2.1.le) (by positivity)) (by norm_num)
  have hBulk := r63b3srcClipped_gammaSource8 (G := G) (c := c) (K := K) (C := C) (δ := δ) hroot.1 hroot.2 hseam hparam.1 hparam.2.1 hCn
    hδ hparam.2.2 (habs.trans hU1) hsmall' hs hdata hD0 hT hpv
    (fun q hq => by simpa only [mul_assoc] using hP q hq) hR hrr
    (by simpa only [Prod.mk.eta] using hA1) hboundary
  have hAbs := r63b3_gammaFromBulk hs hdata hD0
    (fun p hp => lt_of_lt_of_le (by norm_num) (hpv p hp)) hroot.1
    (fun t ht => hT ⟨le_rfl,le_min ht.1 hseam,ht.2⟩)
  have hQBound := hweights.2.2.2.2.2.2.1
  have hPower := Real.rpow_nonneg (abs_nonneg p.1) (2-alphaC c)
  have hLog := hAbs.trans (hBulk.trans (mul_le_mul_of_nonneg_right hQBound hPower))
  have hsplit : |p.1|^(2-alphaC c) = |p.1|^((2-alphaC c)/2)*|p.1|^((2-alphaC c)/2) := by
    rw [← Real.rpow_add (abs_pos.mpr hp.2.1.ne)]
    congr 1
    ring
  have hHalf : Q*|p.1|^(2-alphaC c) ≤ (1/2)*|p.1|^((2-alphaC c)/2) := by
    rw [hsplit,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall.2 (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨hLog,hLog.trans hHalf⟩

end CriticalCollapse.RrChainA
