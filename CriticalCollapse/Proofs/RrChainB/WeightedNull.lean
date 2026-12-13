module

public import CriticalCollapse.Proofs.RrChainB.WeightedDeltaBounds
public import CriticalCollapse.Proofs.RrChainB.RadiusVariation

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph node RR-63-DC2-I2, I4a (RR-63D-C2 §2.6): the exact
weighted source equation on either closed null segment gives the weighted
first-jet bound. The source variation of the appropriate first radius
derivative controls the mixed-radius term. Only open-segment derivatives
are required; all endpoint assumptions are continuity statements. -/
theorem rr63Dc2I2_weightedNullBound {a b R Z0 C0 CF E : ℝ}
    {g dg k T r rE f F p q Z : ℝ → ℝ}
    (hab : a ≤ b) (hgap : b-a ≤ 4*R)
    (hR : 0 ≤ R) (hZ0 : 0 ≤ Z0) (hC0 : 0 ≤ C0) (hCF : 0 ≤ CF) (hE : 0 ≤ E)
    (hg : ContinuousOn g (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hTcont : ContinuousOn T (Icc a b))
    (hgd : ∀ t ∈ Ioo a b, HasDerivAt g (dg t) t)
    (hkd : ∀ t ∈ Ioo a b, HasDerivAt k (T t) t)
    (hvar : k a-k b ≤ 1)
    (hgeom : ∀ t ∈ Ioo a b,
      0 < r t ∧ r t ≤ R ∧ r t/3 ≤ rE t ∧ 0 ≤ Z t ∧ Z t ≤ Z0 ∧
      T t ≤ 0 ∧ |p t| ≤ 1 ∧ |q t| ≤ 1)
    (hf : ∀ t ∈ Ioo a b, |f t| ≤ C0*E*(r t)^3*Z t)
    (hF : ∀ t ∈ Ioo a b, |F t| ≤ CF*E*(r t)^2*Z t)
    (heq : ∀ t ∈ Ioo a b,
      dg t = F t/(2*Real.sqrt (rE t))+T t*f t/(2*Real.sqrt (rE t))-
        f t*q t*p t/(4*(Real.sqrt (rE t))^3)) :
    |g b-g a| ≤ (4*CF+9*C0)*E*R^2*Real.sqrt R*Z0 := by
  let K0 := (CF+2*C0)*E*R*Real.sqrt R*Z0
  let K1 := C0*E*R^2*Real.sqrt R*Z0
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
  have hB (t : ℝ) (ht : t ∈ Ioo a b) : |dg t| ≤ K0+K1*(-T t) := by
    obtain ⟨hr,hrR,hcomp,hZ,hZZ,hT,hp,hq⟩ := hgeom t ht
    have H := rr63Dc2I2_weightedMajorant hr hcomp hC0 hCF hE hZ hT hp hq
      (hf t ht) (hF t ht) (heq t ht)
    have hneg : 0 ≤ -T t := neg_nonneg.mpr hT
    apply H.trans
    dsimp [K0,K1]
    gcongr
  have H := rr63Dc2I2_traceFromRadiusVariation hab hK1 hg hk hTcont hgd hkd hB hvar
  have hm := mul_le_mul_of_nonneg_left hgap hK0
  dsimp only [K0,K1] at H hm
  nlinarith only [H,hm]

/-- Graph node RR-63-DC2-I2, centre endpoint (RR-63D-C2 §2.6):
the cubic scalar estimate supplies the linear-radius majorant needed for
continuity of the weighted first-jet expression on a closed null segment.
No quantitative Taylor constant appears. -/
theorem rr63Dc2I2_weightedTraceContinuous {I : Set ℝ}
    {r rE f a b Z : ℝ → ℝ} {R Z0 C E : ℝ}
    (_hR : 0 ≤ R) (hZ0 : 0 ≤ Z0) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hrE : ContinuousOn rE I) (hf : ContinuousOn f I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (hgeom : ∀ t ∈ I,
      0 ≤ r t ∧ r t ≤ R ∧ r t/3 ≤ rE t ∧ 0 ≤ Z t ∧ Z t ≤ Z0 ∧ |a t| ≤ 1)
    (hbound : ∀ t ∈ I, |f t| ≤ C*E*(r t)^3*Z t) :
    ContinuousOn (fun t => Real.sqrt (rE t)*b t+a t*f t/(2*Real.sqrt (rE t))) I := by
  have hfab (t : ℝ) (ht : t ∈ I) : |f t| ≤ (3*C*E*R^2*Z0)*rE t := by
    obtain ⟨hr,hrR,hcomp,hZ,hZZ,_ha⟩ := hgeom t ht
    have h1 : C*E*(r t)^3*Z t ≤ C*E*(r t)*R^2*Z0 := by
      calc
        _ = C*E*(r t)*(r t)^2*Z t := by ring
        _ ≤ _ := by gcongr
    have hm := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 3*C*E*R^2*Z0 by positivity)
    nlinarith only [hbound t ht,h1,hm]
  exact Rij276.sqrtProduct_expr_continuousOn hrE hf ha hb (by positivity) zero_le_one
    (fun t ht => le_trans (div_nonneg (hgeom t ht).1 (by norm_num : (0 : ℝ) ≤ 3)) (hgeom t ht).2.2.1)
    hfab (fun t ht => (hgeom t ht).2.2.2.2.2)

end CriticalCollapse.RrChainB
