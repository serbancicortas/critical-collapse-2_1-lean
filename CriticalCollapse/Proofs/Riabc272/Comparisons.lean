module

public import CriticalCollapse.Proofs.Riabc272.SourceBounds
public import CriticalCollapse.Proofs.LocexRi184.Preliminary
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211 GarfExact CentreExt

/-- Graph node RIA-BC, final comparisons:
the source preliminary relative errors, two-sided gamma/lapse bounds with
absolute constants, and the second improved outgoing-radius bound hold
globally. These use the already proved one-half source bootstrap bounds. -/
theorem riaBc_global_comparisons {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      |Ω p/partialV (regionK (c^2) K uIn) r p-gamma c p| ≤
        |p.1|^((2-c^2*(c^2+1))/2)*gamma c p ∧
      Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2)*(|p.1|/|p.2|)^(c^2) ≤ Ω p/partialV (regionK (c^2) K uIn) r p ∧
      Ω p/partialV (regionK (c^2) K uIn) r p ≤ 2*Real.exp (1/2)*(|p.1|/|p.2|)^(c^2) ∧
      (1/4)*Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2)*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧
      Ω p ≤ (3/2)*Real.exp (1/2)*(|p.1|/|p.2|)^(c^2) ∧
      |r p-radius p| ≤ ((p.2-p.1)/2)*|p.1|^((2-c^2*(c^2+1))/2) ∧
      |partialV (regionK (c^2) K uIn) r p-1/2| ≤
        radiusConstant Λ (c^2)*K^(-(c^2))*|p.1|^(2-c^2*(c^2+1)) := by
  let R := regionK (c^2) K uIn
  have H := riaBc_global_bootstrap hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hcond := riaBc_threshold_conditions hΛ hc hc1 hK (abs_nonneg uIn) hcut
  have hβ : 0 ≤ (2-c^2*(c^2+1))/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)]
  have hC : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)))
  have hp0 : p ∈ D0 := ⟨hp.2.2.1,hv⟩
  have hU : |p.1| ≤ |uIn| := by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hp.1]
  have hw := (Real.rpow_le_rpow (abs_nonneg _) hU hβ).trans hcond.2.1
  have hrvp : 0 < partialV R r p := by linarith [(hrad p hp).1]
  have hγp : 0 < Ω p/partialV R r p := div_pos (hs.2.2.2.2.2.1 p hp) hrvp
  have hGp : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hcγ := LocexRi184.preliminary_gamma hγp hGp (H p hp).2.1 (by linarith : (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ≤ 1)
  rw [abs_of_pos hγp,abs_of_pos hGp] at hcγ
  have hX : 0 < (|p.1|/|p.2|)^(c^2) :=
    Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne)) _
  have hG := GarfEight.garfEight_gammaSize c hp0
  have hGlo : 2*(4:ℝ)^(-2*c^2)*(|p.1|/|p.2|)^(c^2) ≤ gamma c p :=
    (le_div_iff₀ hX).mp hG.1
  have hGhi : gamma c p ≤ 2*(|p.1|/|p.2|)^(c^2) := (div_le_iff₀ hX).mp hG.2
  have hlog : |Real.log (Ω p/partialV R r p)-Real.log (gamma c p)| ≤ 1/2 := by
    exact (H p hp).2.1.trans (by nlinarith only [hw])
  have hrepr : Real.exp (Real.log (Ω p/partialV R r p)-Real.log (gamma c p))*gamma c p =
      Ω p/partialV R r p := by
    rw [Real.exp_sub,Real.exp_log hγp,Real.exp_log hGp,div_mul_cancel₀ _ hGp.ne']
  have hγlo := (mul_le_mul_of_nonneg_left hGlo (Real.exp_pos (-(1/2:ℝ))).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hlog).1) hGp.le)
  rw [hrepr] at hγlo
  have hγhi := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (abs_le.mp hlog).2) hGp.le).trans
    (mul_le_mul_of_nonneg_left hGhi (Real.exp_pos (1/2)).le)
  rw [hrepr] at hγhi
  have he : Ω p/partialV R r p*partialV R r p = Ω p := div_mul_cancel₀ _ hrvp.ne'
  have hΩlo := (mul_le_mul_of_nonneg_right hγlo (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (by simpa only [he] using mul_le_mul_of_nonneg_left (hrad p hp).1 hγp.le)
  change _ ≤ Ω p/partialV R r p*partialV R r p at hΩlo
  rw [he] at hΩlo
  have hΩhi := (mul_le_mul_of_nonneg_left (hrad p hp).2.1 hγp.le).trans
    (mul_le_mul_of_nonneg_right hγhi (by norm_num : (0:ℝ) ≤ 3/4))
  rw [he] at hΩhi
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hzero : r (p.1,p.1) = 0 :=
    (hdata.1 (p.1,p.1) (htri ⟨le_rfl,le_rfl,hp.2.2.1⟩)).2.mpr rfl
  have hrerr := LocexRi184.preliminary_radius
    (w := (1/2)*|p.1|^((2-c^2*(c^2+1))/2)) hp.2.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (fun t ht => htri ⟨le_rfl,ht.1,ht.2⟩) hzero
    (fun t ht => (H (p.1,t) (htri ⟨le_rfl,ht.1,ht.2⟩)).2.2)
  have hru : r p ≤ |p.1| := by
    have hh := (hrad p hp).2.2.2.2.2.1
    rw [abs_of_neg hu]
    linarith
  have hrp : 0 ≤ r p := (hdata.1 p hp).1
  have hr2 : (r p)^2 ≤ |p.1|^2 := by nlinarith [abs_nonneg p.1]
  have hweight := riaEs_region_weight (sq_nonneg c) hK hp
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr2 hX.le) hC
  have h2 := mul_le_mul_of_nonneg_left hweight hC
  have hpbound := (hrad p hp).2.2.2.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [hcγ.1]
  · convert hγlo using 1; ring
  · convert hγhi using 1; ring
  · convert hΩlo using 1; ring
  · convert hΩhi using 1; ring
  · change |r p-(p.2-p.1)/2| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)] at hrerr
    nlinarith only [hrerr]
  · dsimp only [epsilonK] at h2
    nlinarith only [hpbound,h1,h2]

end CriticalCollapse.Riabc272
