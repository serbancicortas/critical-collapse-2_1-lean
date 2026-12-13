module

public import CriticalCollapse.Proofs.Riabc272.GlobalRadius
public import CriticalCollapse.Proofs.Riabc272.GlobalBounds
public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact CentreExt DoubleNull

/-- Graph node RR-63A-C1, clause 6.1 (RR-63A-CLOSE L198–200):
Cauchy–Schwarz on the actual outgoing null segment, retaining the source
energy and radius factors. This helper consumes precisely the energy
and radius comparison conclusions already proved by RIA-BC and RIA-ES. -/
theorem rr63aC1_c0_from_energy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v R C δ : ℝ} (huv : u ≤ v) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (hE : energy D f (u,v) ≤ C*(R*|u|^(2*δ))) :
    |f (u,v)| ≤ ∫ t in u..v, |partialV D f (u,t)| ∧
    |f (u,v)| ≤ 2*Real.sqrt C*R*|u|^δ := by
  have hc : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn).comp (by fun_prop) hseg
  have hi := Energy2.integral_partialV_segment hD (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hs := interval_schwarz huv (f := fun _ => (1:ℝ)) (g := fun t => partialV D f (u,t))
    continuousOn_const hc
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  rw [hi] at hs
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤ energy D f (u,v) := by
    have hn : 0 ≤ ∫ t in u..v, (partialU D f (t,v))^2 :=
      intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
    dsimp [energy]
    linarith only [hn]
  have hh := mul_le_mul_of_nonneg_left (hflux.trans hE) (sub_nonneg.mpr huv)
  have hh' := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ C*(R*|u|^(2*δ)) by positivity)
  have hex : |u|^(2*δ) = (|u|^δ)^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg u)]
    congr 1
    ring
  rw [hex] at hh hh'
  have hsq := Real.sq_sqrt hC
  have hnon : 0 ≤ 2*Real.sqrt C*R*|u|^δ := by positivity
  constructor
  · rw [← hi]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  · nlinarith only [hs,hh,hh',sq_abs (f (u,v)),abs_nonneg (f (u,v)),hnon,
      mul_nonneg (sq_nonneg (R*|u|^δ)) (show 0 ≤ C by exact hC),
      mul_self_nonneg (|f (u,v)|+2*Real.sqrt C*R*|u|^δ),
      show (2*Real.sqrt C*R*|u|^δ)^2 = 4*C*R^2*(|u|^δ)^2 by
        calc
          _ = 4*(Real.sqrt C)^2*R^2*(|u|^δ)^2 := by ring
          _ = _ := by rw [hsq] ]

/-- Graph node RR-63A-C1, C0 scalar clause (RR-63A-CLOSE L198–200;
arXiv v1 L.1183–1185): the RIA solution obeys the explicit bound with
C_00=2 sqrt(C_E), with the actual null-segment majorant retained. No
energy bound or geometric estimate is added to the source hypotheses. -/
theorem rr63aC1_c0 {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      |φ p-phi c p| ≤ ∫ t in p.1..p.2,
        |partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q) (p.1,t)| ∧
      |φ p-phi c p| ≤ 2*Real.sqrt (energyConstant Λ (c^2) K)*r p*
        |p.1|^((1-c^2)*(3+2*c^2)/2) := by
  let D := regionK (c^2) K uIn
  have hD0 : D ⊆ D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hf : ContDiffOn ℝ 2 (fun q => φ q-phi c q) D :=
    hs.2.2.2.2.1.sub (((garfExact_smooth c).2.of_le (by norm_num) :
      ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hE := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hdiag : (p.1,p.1) ∈ D := htri ⟨le_rfl,le_rfl,hp.2.2.1⟩
  have hz : φ (p.1,p.1)-phi c (p.1,p.1) = 0 := by
    rw [(hcentre p.1 hdiag).2.2.2,(garfExact_centre c p.1 hp.2.1).2.2.2.1]
    simp only [phiCenterLog,sub_self]
  exact rr63aC1_c0_from_energy hs.2.1 hf hp.2.2.1 (hdata.1 p hp).1
    (riaBc_constants_positive (Λ := Λ) (d := c^2) hK).2.1.le
    (fun t ht => htri ⟨le_rfl,ht.1,ht.2⟩) hz
    (by linarith only [(hrad p hp).2.2.2.2.1]) (hE p hp).2.1

end CriticalCollapse.Rij276
