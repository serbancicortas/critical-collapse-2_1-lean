module

public import CriticalCollapse.Proofs.FrontierW74.PerturbedIndex
public import CriticalCollapse.Proofs.EpsChainB.FirstStripConeAnomalyAgreement
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials

@[expose] public section

namespace CriticalCollapse.Cond
open Set DoubleNull Geom Elem NCData EpsChainB GammaCe Rrx294 RrChainB RrChainC RrChainD B0
set_option autoImplicit false

theorem firstStrip_perturbed_parameter (n : ℕ) {eps : ℝ}
    (he : 0 ≤ eps) (he' : eps ≤ 1/2) :
    cEps (b0c n) eps ∈ Icc (b0c n / 2) (b0c n) := by
  have hc : 0 ≤ b0c n := Real.sqrt_nonneg _
  exact ⟨by unfold cEps; nlinarith [mul_nonneg (show 0 ≤ 1/2-eps by linarith) hc],
    by unfold cEps; nlinarith [mul_nonneg he hc]⟩

/-- Keep the first-strip development's perturbed data and supply its
background fields from the identified Region I source. -/
def firstStrip_identifiedSource {t X eps Λ : ℝ}
    (original background : NonCollapsingSolutionData t X eps Λ)
    (hr : EqOn original.radiusEps background.radius (Prod.mk t '' Icc t X))
    (hφ : EqOn original.phiEps (fun p => (1-eps)*background.phi p)
      (Prod.mk t '' Icc t X)) :
    NonCollapsingSolutionData t X eps Λ :=
  { original with
      domain := background.domain
      OmegaSq := background.OmegaSq
      radius := background.radius
      phi := background.phi
      solution := background.solution
      cone := background.cone
      radius_data := fun v hv => hr ⟨v,hv,rfl⟩
      scalar_data := fun v hv => hφ ⟨v,hv,rfl⟩
      dRadius_pos := background.dRadius_pos
      Omega_vertex := background.Omega_vertex
      dRadius_vertex := background.dRadius_vertex }

/-- Positive radius and outgoing radius derivative follow uniformly from the
first-strip relative estimates after reducing the incoming-time cutoff. -/
theorem firstStrip_positive_of_relativeBounds {c Cr Cd : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1) (hCr : 0 < Cr) (hCd : 0 < Cd) :
    ∃ U > 0, ∀ (d Λ u : ℝ) (p : ℝ × ℝ) (r rv : ℝ),
      d ∈ Icc (c/2) c → u ∈ Ico (-U) 0 → u ≤ p.1 → p.1 < 0 →
      |r-|p.1|/2| ≤ Cr*|p.1|^(d^2+2) →
      (∃ e : ℝ, |e| ≤ Cd*|p.1|^(2-alphaC d) ∧ rv = dvRA d Λ p*(1+e)) →
      0 < r ∧ 0 < rv := by
  let β := 2-alphaC c
  have hβ : 0 < β := by
    change 0 < 2-c^2*(c^2+1)
    have hsq : c^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hc') (show 0 < 1+c by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hsq) (show 0 < c^2+2 by positivity)]
  let W := (1/(2*Cd))^(1/β)
  let U := min 1 (min (1/(4*Cr)) W)
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨U, lt_min zero_lt_one (lt_min (by positivity) hW), ?_⟩
  intro d Λ u p r rv hd hu hup hp hr hrv
  have hx : 0 < |p.1| := abs_pos.mpr hp.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp]; linarith [hu.1]
  have hx1 : |p.1| ≤ 1 := hxU.trans (min_le_left _ _)
  have hxR : |p.1| ≤ 1/(4*Cr) :=
    hxU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxW : |p.1| ≤ W :=
    hxU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd₀ : 0 ≤ d := (by linarith : 0 ≤ c/2).trans hd.1
  have hd₂ : d^2 ≤ c^2 := pow_le_pow_left₀ hd₀ hd.2 2
  have hβd : β ≤ 2-alphaC d := by
    change 2-c^2*(c^2+1) ≤ 2-d^2*(d^2+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd₂)
      (show 0 ≤ c^2+d^2+1 by positivity)]
  have hRadiusPower : |p.1|^(d^2+2) ≤ |p.1|^2 := by
    rw [← Real.rpow_two |p.1|]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [sq_nonneg d])
  have hxR' := (le_div_iff₀ (by positivity : 0 < 4*Cr)).mp hxR
  have hr' := (abs_le.mp hr).1
  have hr'' := mul_le_mul_of_nonneg_left hRadiusPower hCr.le
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1 - |p.1| * (4*Cr) by linarith) hx.le]
  obtain ⟨e, he, rfl⟩ := hrv
  have hPower : |p.1|^(2-alphaC d) ≤ 1/(2*Cd) := calc
    _ ≤ |p.1|^β := Real.rpow_le_rpow_of_exponent_ge hx hx1 hβd
    _ ≤ W^β := Real.rpow_le_rpow hx.le hxW hβ.le
    _ = _ := by
      dsimp only [W]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1/(2*Cd)),
        one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hSmall := he.trans (mul_le_mul_of_nonneg_left hPower hCd.le)
  have hHalf : Cd*(1/(2*Cd)) = 1/2 := by field_simp
  rw [hHalf] at hSmall
  exact mul_pos Phias301.dvRA_pos (by linarith [(abs_le.mp hSmall).1])

theorem firstStrip_invFunOn_congr {f g : ℝ → ℝ} {J : Set ℝ}
    (h : EqOn f g J) : Function.invFunOn f J = Function.invFunOn g J := by
  classical
  funext y
  let chooseInv (P : ℝ → Prop) : ℝ :=
    if hp : ∃ x, P x then Classical.choose hp else Classical.choice inferInstance
  change chooseInv (fun x => x ∈ J ∧ f x = y) =
    chooseInv (fun x => x ∈ J ∧ g x = y)
  congr 1
  funext x
  apply propext
  exact ⟨fun hx => ⟨hx.1, (h hx.1).symm.trans hx.2⟩,
    fun hx => ⟨hx.1, (h hx.1).trans hx.2⟩⟩

/-- The logarithmic lapse transformation uses the full chart domains, including
their endpoints and any incoming crossing of the correction seam. -/
theorem firstStrip_logLapseChartIdentity {z Vend Λ : ℝ} {H : ℝ → ℝ}
    {T : Set (ℝ × ℝ)} {L R φ : ℝ × ℝ → ℝ}
    (hz : z < Vend) (hH : ContDiffOn ℝ 1 H (Icc z Vend))
    (hMap : MapsTo Prod.snd T (Icc z Vend)) (hSol : IsDoubleNullSolution 3 Λ T L R φ) :
    let J := Icc z Vend
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let inv := Function.invFunOn χ J
    let logLHat := fun q : ℝ × ℝ =>
      Real.log (L (q.1, inv q.2) * Real.exp (-H (inv q.2)))
    ∀ q ∈ T, partialV T (fun p => Real.log (L p)) q =
      Real.exp (H q.2) * partialV (F '' T) logLHat (F q) + derivWithin H J q.2 := by
  intro J χ F inv logLHat q hq
  have hL : ContDiffOn ℝ 1 L T := hSol.2.2.1.of_le (by norm_num)
  have hJet := (rr64b1_correctedLapsePartials hz hH hSol.2.1 hMap hL
    hSol.2.2.2.2.2.1 q hq).2.2
  change partialV (F '' T) logLHat (F q) =
    Real.exp (-H q.2) * (partialV T (fun p => Real.log (L p)) q -
      derivWithin H J q.2) at hJet
  rw [hJet, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (sub_add_cancel _ _).symm

/-- At fixed positive epsilon, a sufficiently small test parameter puts the
RR-F1-FA test coordinate above the upper incoming endpoint. -/
theorem firstStrip_testCoordinateAbove {c eps uIn δ₀ : ℝ}
    (heps : 0 < eps) (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioo (0 : ℝ) δ₀, uEps eps < -min |uIn| ((δ*eps)^(1/(c^2+1))) := by
  let a := c^2+1
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := uEps_neg heps
  let δ := min (δ₀/2) ((-uEps eps)^a/(2*eps))
  have hpow : 0 < (-uEps eps)^a := Real.rpow_pos_of_pos (neg_pos.mpr ht) _
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (div_pos hpow (by positivity))
  refine ⟨δ, ⟨hδ, (min_le_left ..).trans_lt (half_lt_self hδ₀)⟩, ?_⟩
  have hSmall : δ*eps < (-uEps eps)^a := by
    have h := (le_div_iff₀ (show 0 < 2*eps by positivity)).mp
      (min_le_right (δ₀/2) ((-uEps eps)^a/(2*eps)))
    nlinarith only [h,hpow]
  have hRoot := Real.rpow_lt_rpow (mul_nonneg hδ.le heps.le) hSmall (one_div_pos.mpr ha)
  rw [← Real.rpow_mul (neg_nonneg.mpr ht.le), mul_one_div_cancel ha.ne', Real.rpow_one] at hRoot
  rw [← neg_neg (uEps eps)]
  exact neg_lt_neg ((min_le_right |uIn| ((δ*eps)^(1/a))).trans_lt hRoot)

/-- The horizontal matching point and the graph below the horizontal
segment both belong to the power strip. -/
theorem firstStrip_matchingGraph {uIn t K β : ℝ} (ht : t < 0)
    (hK : 0 < K) (hβ : 0 < β) :
    let VC := fun x : ℝ => -(K * |x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let T := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
    ∀ q ∈ T, (uC q.2,q.2) ∈ T ∧ ∀ x ∈ Icc q.1 (uC q.2), (x,VC x) ∈ T := by
  intro VC uC T q hq
  obtain ⟨s, ⟨hs, he⟩, _⟩ := realFirstStrip_matchingPoint ht hK hβ hq
  obtain ⟨hs₀,hseg⟩ := realFirstStrip_horizontal ht hK hβ hq hs he
  have hInv : uC q.2 = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ hs₀ he
  rw [hInv]
  refine ⟨hseg s ⟨hs.1,le_rfl⟩, ?_⟩
  intro x hx
  have h := hseg x hx
  exact ⟨h.1,h.2.1,le_rfl,h.2.2.1.trans h.2.2.2⟩

end CriticalCollapse.Cond
