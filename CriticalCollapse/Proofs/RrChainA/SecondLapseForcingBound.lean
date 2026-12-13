module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseForcing
public import CriticalCollapse.Proofs.Ria279.LapseB19Source

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276 Ria279

/-- R63B-4 K5c, arXiv v1 L.1236. The improved first scalar estimates and
the second outgoing scalar estimate control the commuted lapse equation
at the crude scale, including the contribution of the physical lapse. -/
theorem r63b4_secondLapseForcingBound {S : Set (ℝ × ℝ)} {Λ c A B C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ S Ω r φ) (hS : S ⊆ D0)
    (hc : |c| ≤ 1) (hd : 1/2 ≤ c^2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ S) (hcl : p ∈ closure (interior S))
    (hr : 0 ≤ r p) (hrU : r p ≤ |p.1|) :
    let f := fun q => φ q-phi c q
    let X := (|p.1|/|p.2|)^(c^2)
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    |p.1|^2*X ≤ 1 →
    |partialU S (partialV S f) p| ≤ A*r p*Z →
    |partialV S f p| ≤ A*(r p)^2*Z →
    |partialU S f p| ≤ A*(r p*Z*|p.2|) →
    |partialV S (partialV S f) p| ≤ B*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) →
    |partialV S Ω p| ≤ C*X/|p.2| →
    |partialU S (partialV S (partialV S (logLapseError Ω c))) p| ≤
      (A*(1+A)+A+A*(1+B)+B+(|Λ|/2)*C)*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro f X Z hsmall huv hv hu hvv hΩ
  have hRef := garfExact_solution c 3 (by norm_num)
  have hRefS := Model2.isDoubleNullSolution_mono hRef hS hs.2.1
  have hg := hRef.2.2.2.2.1
  have hf := hs.2.2.2.2.1
  have hU : 0 < |p.1| := abs_pos.mpr ((hS hp).1.trans_lt (hS hp).2).ne
  have hV : 0 < |p.2| := abs_pos.mpr (hS hp).2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg (hS hp).2,abs_of_neg ((hS hp).1.trans_lt (hS hp).2)]
    exact neg_le_neg (hS hp).1
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have heZ : Z = X*G := c2phiL_scalar_weight hU hV
  have heT : |p.1|^(c^2)*|p.2|^(-c^2-1) = X/|p.2| := c2phiMain_T_weight hU hV
  have hGsq : |p.1| *|p.2| *G^2 = 1 := by
    dsimp only [G]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hr2 : (r p)^2*X ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hr hU.le).2 hrU) hX).trans hsmall
  have hRX : r p*X ≤ G := by
    have hz := (ribB15_weights (d := c^2) hV hVU).2.2.1
    have hs2 : r p*|p.1| *Z*|p.2| ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hz (mul_nonneg hr hU.le)
      have hm := mul_le_mul_of_nonneg_right hrU (mul_nonneg hU.le hX)
      nlinarith only [hh,hm,hsmall]
    rw [heZ] at hs2
    have hm := mul_le_mul_of_nonneg_right hs2 hG
    rw [show r p*|p.1| *(X*G)*|p.2| *G = (r p*X)*(|p.1| *|p.2| *G^2) by ring,
      hGsq,mul_one,one_mul] at hm
    exact hm
  have eU := Model2.partialU_subset hS hs.2.1 hp (hg.differentiableOn (by norm_num) p (hS hp))
  have eV : EqOn (partialV S (phi c)) (partialV D0 (phi c)) S := fun q hq =>
    Model2.partialV_subset hS hs.2.1 hq (hg.differentiableOn (by norm_num) q (hS hq))
  have eVU : partialV S (partialU S (phi c)) p = partialU D0 (partialV D0 (phi c)) p := by
    rw [(partialUV_comm_withinAt hs.2.1 hp (hRefS.2.2.2.2.1.of_le (by norm_num) p hp) hcl).symm,
      partialU_congr eV hp]
    exact Model2.partialU_subset hS hs.2.1 hp
      (differentiableWithinAt_partialV (hg.of_le (by norm_num)) hRef.2.1 (hS hp))
  have eVV : partialV S (partialV S (phi c)) p = partialV D0 (partialV D0 (phi c)) p := by
    rw [partialV_congr eV hp]
    exact Model2.partialV_subset hS hs.2.1 hp
      (differentiableWithinAt_partialV (hg.of_le (by norm_num)) hRef.2.1 (hS hp))
  have efU : EqOn (partialU S f) (fun q => partialU S φ q-partialU S (phi c) q) S :=
    fun q hq => partialU_sub (hs.2.1 q hq) (hf.differentiableOn (by norm_num) q hq)
      (hRefS.2.2.2.2.1.differentiableOn (by norm_num) q hq)
  have efV : EqOn (partialV S f) (fun q => partialV S φ q-partialV S (phi c) q) S :=
    fun q hq => partialV_sub (hs.2.1 q hq) (hf.differentiableOn (by norm_num) q hq)
      (hRefS.2.2.2.2.1.differentiableOn (by norm_num) q hq)
  have efVU : partialU S (partialV S f) p = partialV S (partialU S φ) p-
      partialV S (partialU S (phi c)) p := by
    rw [partialUV_comm_withinAt hs.2.1 hp ((hf.sub hRefS.2.2.2.2.1).of_le (by norm_num) p hp) hcl,
      partialV_congr efU hp]
    exact partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialU (hf.of_le (by norm_num)) hs.2.1 hp)
      (differentiableWithinAt_partialU (hRefS.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp)
  have efVV : partialV S (partialV S f) p = partialV S (partialV S φ) p-
      partialV S (partialV S (phi c)) p := by
    rw [partialV_congr efV hp]
    exact partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV (hf.of_le (by norm_num)) hs.2.1 hp)
      (differentiableWithinAt_partialV (hRefS.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp)
  have bg := GarfEight.garfEight_sourceBounds c hc (hS hp)
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU hd
  have hgu : |partialU S (phi c) p| ≤ 1/|p.1| := by
    rw [eU]
    simpa only [Real.rpow_neg_one,one_div] using bg.1
  have hgv : |partialV S (phi c) p| ≤ G := by
    rw [eV hp]
    simpa only [G,abs_mul] using bg.2.1
  have hguv : |partialV S (partialU S (phi c)) p| ≤ G/|p.1| := by
    rw [eVU,← hbg.2.2.1]
    exact bg.2.2.1
  have hgvv : |partialV S (partialV S (phi c)) p| ≤ G/|p.2| := by
    rw [eVV,← hbg.2.2.2]
    exact bg.2.2.2.1
  rw [heZ] at huv hv hu
  rw [show B*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) =
      B*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) by ring, heT] at hvv
  have hv' : |partialV S φ p| ≤ (1+A)*G := by
    rw [show partialV S φ p = partialV S f p+partialV S (phi c) p by linarith only [efV hp]]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hA) hG
    exact (abs_add_le _ _).trans ((add_le_add hv hgv).trans (by nlinarith only [hh]))
  have hvv' : |partialV S (partialV S φ) p| ≤ (1+B)*G/|p.2| := by
    rw [show partialV S (partialV S φ) p = partialV S (partialV S f) p+
      partialV S (partialV S (phi c)) p by linarith only [efVV]]
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRX hB) hV.le
    exact (abs_add_le _ _).trans ((add_le_add hvv hgvv).trans (by
      have hNormalize : B*r p*(X/|p.2|) = B*(r p*X)/|p.2| := by ring
      rw [hNormalize,show (1+B)*G/|p.2| = B*G/|p.2|+G/|p.2| by ring]
      exact add_le_add hh le_rfl))
  have hF := rrF1L1_secondJetForcing hs hRefS hp hcl
  change partialU S (partialV S (partialV S (logLapseError Ω c))) p = _ at hF
  have hEq : partialU S (partialV S (partialV S (logLapseError Ω c))) p =
      -(partialU S (partialV S f) p*partialV S φ p+
        partialV S (partialU S (phi c)) p*partialV S f p+
        partialU S f p*partialV S (partialV S φ) p+
        partialU S (phi c) p*partialV S (partialV S f) p)+(Λ/2)*partialV S Ω p := by
    rw [hF,efVU,efVV,efV hp,efU hp]
    ring
  have hh := ribLapse2_pointwise (CV := 1+A) (C2 := 1+B) hU hV hr hrU hX hG hGsq hA
    (show 0 ≤ 1+A by positivity) (show 0 ≤ 1+B by positivity) hB hC
    (by convert huv using 1; ring) hv' hguv
    (by convert hv using 1; ring) (by convert hu using 1; ring)
    hvv' hgu (by convert hvv using 1; ring) hΩ hEq
  calc
    _ ≤ (A*(1+A)+A+A*(1+B)+B+(|Λ|/2)*C)*X/|p.2| := hh
    _ = _ := by rw [mul_div_assoc,← heT,← mul_assoc]

end CriticalCollapse.RrChainA
