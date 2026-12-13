module

public import CriticalCollapse.Proofs.EpsChainB.RealResidualIntegral
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualWeight
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2, row 3 (arXiv v1 L.1702): the explicit approximate scalar
supplies the squared-residual double integral on its actual curved
real-power domain. One positive cone cutoff, epsilon cutoff and
coefficient precede epsilon, both cone endpoints and the matching traces.
The trace bounds are construction inputs; no derivative, residual or
double-integral row is assumed. -/
theorem firstStrip_approximateResidualIntegral_uniform
    (n c Λ T L : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 2 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T * |v|^(-(1/2):ℝ)) →
      (∀ u ∈ Ico uIn 0, |derivWithin φC (Ico uIn 0) u| ≤ L * |u|⁻¹) →
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-a)⁻¹ q.2)
      let F := fun q : ℝ × ℝ =>
        2 * partialU R (partialV R Φ) (w q) +
          (-(w q).1/2)⁻¹ * (-(1/2)) * partialV R Φ (w q) +
          (-(w q).1/2)⁻¹ * dvRA ce Λ (w q) * partialU R Φ (w q)
      ∀ u uR V : ℝ, uIn ≤ u → u ≤ uR → uR < 0 →
      negativePowerChart (1-a) (vCurve ce Λ uR) = V →
      (∫ t in u..uR,
        ∫ W in negativePowerChart (1-a) (vCurve ce Λ t)..V,
          |t| * |W|^(4*m-2) * F (t,W)^2) ≤
            B * |u|^(2+(4*m-1)/(4*m^2)) := by
  have hn0 : 0 < n := by linarith
  have hc1 : c^2 < 1 := by
    rw [hc]
    linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  obtain ⟨UP,hUP,P,hP,HP⟩ := firstStrip_approximateResidualWeight_uniform c Λ T L hc1 hΛ hT hL
  obtain ⟨E,hE,hE1,HE⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min UP 1
  let H := max 1 (|Λ|^2)
  let B := 2*P*max 1 (H^(2*n-1))
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,lt_min hUP one_pos,E,hE,B,hB,?_⟩
  intro eps heps ce a m uIn huIn θC φC hθ hφ hθdata hφdata R Φ w F
    u uR V huInu hu huR hmatch
  obtain ⟨ha,ha1,hml,hmn,hsquare⟩ := HE c hc eps heps
  change 3/4 ≤ a at ha
  change a < 1 at ha1
  change n-0.02 ≤ m at hml
  change m ≤ n at hmn
  change RiiEps.squareParameter m = a at hsquare
  have heps1 : eps ∈ Icc (0:ℝ) 1 := ⟨heps.1,heps.2.trans hE1⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP 1],huIn.2⟩
  have hu1 : -1 ≤ u := by linarith [huIn.1,min_le_right UP 1]
  have hce : ce ≠ 0 := by
    intro hz
    have ha' : (3/4:ℝ) ≤ ce^2 := ha
    rw [hz] at ha'
    norm_num at ha'
  have hp : 0 < 1-a := sub_pos.mpr ha1
  have hk := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1
  let K := (curveCoeffEps c Λ eps)^(1-a)
  have hcurve (t : ℝ) :
      negativePowerChart (1-a) (vCurve ce Λ t) = -(K * |t|^(2-alphaC ce)) := by
    have hh := firstStripPower_matchingCurve hΛ hce t
    simpa only [Eps290.vCurveEps_eq_vCurve,alphaEps,alphaC] using hh
  have hα : RiiEps.alphaParameter m = alphaC ce := by
    dsimp [RiiEps.alphaParameter,alphaC]
    rw [hsquare]
  have hmatch' : -(K*(-uR)^(2-RiiEps.alphaParameter m)) = V := by
    rw [hα,← abs_of_neg huR,← hcurve]
    exact hmatch
  have Hbound := realFirstStrip_residualSquareIntegral (F := F) hn hml hmn hu huR hu1
    hk.1 hk.2 hP.le hmatch' (by
      intro t ht W hW
      have ht0 : t < 0 := ht.2.trans_lt huR
      have hvc0 : vCurve ce Λ t < 0 := by
        rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hce)]
        exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos ce hΛ)
          (Real.rpow_pos_of_pos (abs_pos.mpr ht0.ne) _))
      have hvcR : vCurve ce Λ uR < 0 := by
        rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hce)]
        exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos ce hΛ)
          (Real.rpow_pos_of_pos (abs_pos.mpr huR.ne) _))
      have hV0 : V < 0 := by
        rw [← hmatch]
        exact (negativePowerChart_diffeomorphism hp 1).mapsTo hvcR
      have hW0 : W < 0 := hW.2.trans_lt hV0
      let v := negativePowerChart (1-a)⁻¹ W
      have hv0 : v < 0 := (negativePowerChart_diffeomorphism hp 1).mapsTo_inv hW0
      have hforward : negativePowerChart (1-a) v = W := by
        simpa only [inv_inv] using negativePowerChart_inverse (inv_ne_zero hp.ne') hW0
      have hlower : vCurve ce Λ t ≤ v := by
        apply ((negativePowerChart_diffeomorphism hp 1).strictMonoOn.le_iff_le hvc0 hv0).mp
        rw [hforward,hcurve,← hα,abs_of_neg ht0]
        exact hW.1
      have htR : (t,v) ∈ R := ⟨huInu.trans ht.1,ht0,hlower,hv0⟩
      have Ht := HP eps heps1 ha uIn huP θC φC hθ hφ hθdata hφdata (t,v) htR
      change |t| * |negativePowerChart (1-a) v|^(4*m-2) * F (t,W)^2 ≤
        P*(|t|^(2-2*alphaC ce)*|negativePowerChart (1-a) v|^(2*m-2)+|t|^(2*a+1)) at Ht
      simpa only [hforward,abs_of_neg ht0,abs_of_neg hW0,hα,hsquare] using Ht)
  have heq : (∫ t in u..uR,
      ∫ W in negativePowerChart (1-a) (vCurve ce Λ t)..V,
        |t| * |W|^(4*m-2) * F (t,W)^2) =
      (∫ t in u..uR, ∫ W in -(K*(-t)^(2-RiiEps.alphaParameter m))..V,
        |t| * |W|^(4*m-2) * F (t,W)^2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    dsimp only
    rw [hcurve,hα,abs_of_neg (ht.2.trans_lt huR)]
  rw [heq,abs_of_neg (hu.trans_lt huR)]
  exact Hbound

end CriticalCollapse.EpsChainB
