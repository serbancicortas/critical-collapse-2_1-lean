module

public import CriticalCollapse.Proofs.RrChainB.CForcingIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory NCData Elem DoubleNull RiEps

/-- Graph node RR-63-C, Step C2 (P63-65-RERUNS section 3.3):
the two forcing weights give a continuous majorant for F squared over
the epsilon radius, using only the division-free radius comparison. -/
theorem rr63C_forcingSquareMajorant {F B eps r rE H J : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ eps) (hr : 0 ≤ r) (hrE : 0 < rE)
    (hcomp : r ≤ 3*rE) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hF : |F| ≤ B*eps*(r*H+r^2*J)) :
    F^2/rE ≤ 6*B^2*eps^2*(r*H^2+r^3*J^2) := by
  have HS := (sq_le_sq₀ (abs_nonneg F) (by positivity : 0 ≤ B*eps*(r*H+r^2*J))).2 hF
  rw [sq_abs] at HS
  have Hsum : (r*H+r^2*J)^2 ≤ 2*(r^2*H^2+r^4*J^2) := by
    nlinarith only [sq_nonneg (r*H-r^2*J)]
  have Hsum' := mul_le_mul_of_nonneg_left Hsum (show 0 ≤ B^2*eps^2 by positivity)
  have Hr2 : r^2 ≤ 3*rE*r := by nlinarith only [mul_le_mul_of_nonneg_right hcomp hr]
  have Hr4 : r^4 ≤ 3*rE*r^3 := by
    have H := mul_le_mul_of_nonneg_right hcomp (pow_nonneg hr 3)
    nlinarith only [H]
  have HA := mul_le_mul_of_nonneg_right Hr2 (sq_nonneg H)
  have HB := mul_le_mul_of_nonneg_right Hr4 (sq_nonneg J)
  have HC := mul_le_mul_of_nonneg_left (add_le_add HA HB)
    (show 0 ≤ 2*B^2*eps^2 by positivity)
  apply (div_le_iff₀ hrE).2
  nlinarith only [HS,Hsum',HC]

/-- Graph node RR-63-C, Step C2 (P63-65-RERUNS section 3.3):
the actual source forcing is bounded from the rough radius bootstrap and
background scalar bounds. No energy estimate is assumed in this helper. -/
theorem rr63C_sourceForcingBound {D : Set (ℝ × ℝ)}
    {r rE phi : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {eps B P U H J : ℝ}
    (hr : 0 < r p) (hU : 0 < U) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (he : 0 ≤ eps) (hJ : 0 ≤ J)
    (hdr : |radiusDifference r rE p| ≤ B*eps*(r p)^2*U)
    (hdru : |partialU D (radiusDifference r rE) p| ≤ B*eps*r p*U)
    (hdrv : |partialV D (radiusDifference r rE) p| ≤ B*eps*(r p)^2*(U*J))
    (hfuv : |partialU D (partialV D (fun q => (1-eps)*phi q)) p| ≤ P/(r p)/U*H)
    (hfv : |partialV D (fun q => (1-eps)*phi q) p| ≤ P/U*H)
    (hfu : |partialU D (fun q => (1-eps)*phi q) p| ≤ P/U) :
    |scalarDifferenceForcing D r rE phi eps p| ≤
      (3*B*P)*eps*(r p*H+(r p)^2*J) := by
  let dr := radiusDifference r rE
  let fs := fun q => (1-eps)*phi q
  have H1 : |2*dr p*partialU D (partialV D fs) p| ≤ 2*B*P*eps*r p*H := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have HM := mul_le_mul (mul_le_mul_of_nonneg_left hdr (by norm_num : (0 : ℝ) ≤ 2))
      hfuv (abs_nonneg _) (by positivity : 0 ≤ 2*(B*eps*(r p)^2*U))
    exact HM.trans_eq (by field_simp)
  have H2 : |partialU D dr p*partialV D fs p| ≤ B*P*eps*r p*H := by
    rw [abs_mul]
    exact (mul_le_mul hdru hfv (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have H3 : |partialV D dr p*partialU D fs p| ≤ B*P*eps*(r p)^2*J := by
    rw [abs_mul]
    exact (mul_le_mul hdrv hfu (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have Hsum := (abs_add_le (2*dr p*partialU D (partialV D fs) p+
      partialU D dr p*partialV D fs p) (partialV D dr p*partialU D fs p)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  change |-(2*dr p*partialU D (partialV D fs) p+
    partialU D dr p*partialV D fs p+partialV D dr p*partialU D fs p)| ≤ _
  rw [abs_neg]
  have Hpos : 0 ≤ B*P*eps*(r p)^2*J := by positivity
  nlinarith only [Hsum,H1,H2,H3,Hpos]

/-- Graph node RR-63-C, Step C2 (F1),(F2), P63-65-RERUNS section 3.3:
on the actual epsilon region the logarithmic forcing kernel is bounded
by the I-c weight. Its constant precedes theta and all source indices. -/
theorem rr63C_actualLogForcingIntegral {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ C > 0, ∀ c theta eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) →
      0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Lambda eps,
        (∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2, |s| * |t|⁻¹) ≤
          C*theta⁻¹*|p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta) := by
  obtain ⟨K,hK,Khi,_hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hLambda
  refine ⟨|Real.log K|+2,by positivity,?_⟩
  intro c theta eps uIn hc ht he0 he16 huIn p hp
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_iff₀ (by positivity : 0 < 40*(n : ℝ))).2
    (by linarith only [hn4]))
  have hsh := Rrx294.rrP_parameterShifts hc0 hc1 he0.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce hu)
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [huIn,hp.1]
  have hcurve : K*|p.1|^(c^2+2) ≤ |p.2| := by
    have H := hp.2.2.2
    rw [RrChainA.rrP_curveFormula hce] at H
    rw [abs_of_neg hv]
    have Hpow := Real.rpow_le_rpow_of_exponent_ge hU hU1
      (show (cEps c eps)^2+2 ≤ c^2+2 by linarith only [hsh.2.2.2.2.1])
    have Hmul := mul_le_mul (HK c eps hc he0.le he16).1 Hpow
      (by positivity) (RrChainA.rrP_curveCoefficient_pos hLambda).le
    exact Hmul.trans (by linarith only [H])
  have HI := rr63C_truncatedForcingLog hp.2.2.1 hp.2.1 hv
  have HL := rr63C_curveLogWidth hU hU1 hK hc1.le ht.1 ht1 hcurve
  have HM := mul_le_mul_of_nonneg_left HL (sq_nonneg |p.1|)
  have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
  have hbeta : 3-c^2-2*(c^2)^2 =
      2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2 := by field_simp [hcne]; ring
  have hpower : |p.1|^2*|p.1|^(-theta) = |p.1|^(2-theta) := by
    rw [← Real.rpow_two,← Real.rpow_add hU]
    congr 1
  have he : 3-c^2-2*(c^2)^2-4*theta ≤ 2-theta := by
    nlinarith only [hc0,ht.1,sq_nonneg (c^2-7/8)]
  have HP := Real.rpow_le_rpow_of_exponent_ge hU hU1 he
  rw [hbeta] at HP
  have HMP := mul_le_mul_of_nonneg_left HP
    (mul_nonneg (by positivity : 0 ≤ |Real.log K|+2) (inv_pos.mpr ht.1).le)
  calc
    _ ≤ |p.1|^2*((|Real.log K|+2)*theta⁻¹*|p.1|^(-theta)) := HI.trans HM
    _ = (|Real.log K|+2)*theta⁻¹*|p.1|^(2-theta) := by
      rw [← hpower]; ring
    _ ≤ _ := HMP

/-- Graph node RR-63-C, Step C2 (F1)--(F3), P63-65-RERUNS section 3.3:
the complete continuous forcing-square majorant integrates with the
source energy weight. The two constants precede theta and every source
index, and the borderline theta/n gain is retained. -/
theorem rr63C_actualForcingMajorantIntegral {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ CL > 0, ∃ CP > 0, ∀ c theta eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) →
      0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Lambda eps, ∀ R B : ℝ,
        0 ≤ R → R ≤ |p.1| → 0 ≤ B →
          (∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2,
            6*B^2*eps^2*(R*(|s| * |t|⁻¹)+
              R^3*(|s|^(2*c^2+2*theta-2)*|t|^(-2*c^2-2*theta)))) ≤
            6*B^2*eps^2*R*
              |p.1|^(2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta)*
                (CL*theta⁻¹+CP*|uIn|^(theta/(n : ℝ))) := by
  obtain ⟨CL,hCL,HL⟩ := rr63C_actualLogForcingIntegral hn hLambda
  obtain ⟨CP,hCP,HP⟩ := rr63C_actualBorderlineIntegral hn hLambda
  refine ⟨CL,hCL,CP,hCP,?_⟩
  intro c theta eps uIn hc ht he0 he16 huIn p hp R B hR hRU hB
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce hu)
  let T := deltaTriangle (uEps eps) p
  let A := fun q : ℝ × ℝ => |q.1| * |q.2|⁻¹
  let P := fun q : ℝ × ℝ => |q.1|^(2*c^2+2*theta-2)*|q.2|^(-2*c^2-2*theta)
  have hA : ContinuousOn A T := by
    apply ContinuousOn.mul continuous_fst.abs.continuousOn
    exact continuous_snd.abs.continuousOn.inv₀ fun q hq =>
      (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne'
  have hP : ContinuousOn P T := by
    apply ContinuousOn.mul
    · exact continuous_fst.abs.continuousOn.rpow_const fun q hq =>
        Or.inl (abs_pos.mpr (hq.2.2.1.trans_lt (hq.2.2.2.trans_lt hv)).ne).ne'
    · exact continuous_snd.abs.continuousOn.rpow_const fun q hq =>
        Or.inl (abs_pos.mpr (hq.2.2.2.trans_lt hv).ne).ne'
  have HS := rr63C_truncatedIntegralAdd hp.2.2.1 hp.2.1 (hA.const_mul R) (hP.const_mul (R^3))
  have HS' :
      (∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2,
        6*B^2*eps^2*(R*A (s,t)+R^3*P (s,t))) =
      6*B^2*eps^2*(R*(∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2, A (s,t))+
        R^3*(∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2, P (s,t))) := by
    simp_rw [intervalIntegral.integral_const_mul]
    simpa only [intervalIntegral.integral_const_mul] using congrArg (fun x => 6*B^2*eps^2*x) HS
  change (∫ s in p.1..min p.2 (uEps eps), ∫ t in s..p.2,
    6*B^2*eps^2*(R*A (s,t)+R^3*P (s,t))) ≤ _
  rw [HS']
  have HA := mul_le_mul_of_nonneg_left (HL c theta eps uIn hc ht he0 he16 huIn p hp) hR
  have HB := HP c theta eps uIn hc ht he0 he16 huIn p hp R hR hRU
  have HM := mul_le_mul_of_nonneg_left (add_le_add HA HB)
    (show 0 ≤ 6*B^2*eps^2 by positivity)
  dsimp only [A,P] at *
  nlinarith only [HM]

end CriticalCollapse.RrChainB
