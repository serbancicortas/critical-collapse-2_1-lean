module

public import CriticalCollapse.Proofs.RrChainB.WeightedCommuted

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2 (RR-63D-C2, sections 3.4--3.6): the
four commuted terms have one point-independent coefficient. Both scalar
weights are retained, so the potential derivative uses the second weight
and its cubic denominator uses the first weight. These are explicit
analytic majorants, not abbreviated named predecessor conclusions. -/
theorem rr63Dc2_fourTermBound
    {r R E Z Y Q V B C F Fv f fv rv P Pv W : ℝ}
    (hr : 0 < r) (hRlo : r/3 ≤ R) (hRhi : R ≤ 3*r)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hQ : 0 ≤ Q)
    (hV : 0 < V) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hZY : Z ≤ Y) (hZQ : Z*Q ≤ Y) (hrv : |rv| ≤ 1)
    (hF : |F| ≤ C*E*r^2*Z) (hFv : |Fv| ≤ C*E*r*Y)
    (hf3 : |f| ≤ C*E*r^3*Z) (hf2 : |f| ≤ C*E*r^2*Z*V)
    (hfv : |fv| ≤ C*E*r^2*Z)
    (hP : |P| ≤ B/r^2) (hPv : |Pv| ≤ B/(r^2*V)*Q+B/r^3)
    (hW : W = Fv/(2*Real.sqrt R)-F*rv/(4*(Real.sqrt R)^3)+
      Pv*(Real.sqrt R*f)+P*(rv*f/(2*Real.sqrt R)+Real.sqrt R*fv)) :
    |W| ≤ (3+7*B)*C*E*Real.sqrt r*Y := by
  have hR : 0 < R := by linarith only [hr,hRlo]
  let S := Real.sqrt R
  let T := Real.sqrt r
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hT : 0 < T := Real.sqrt_pos.mpr hr
  have hS2 : S^2 = R := Real.sq_sqrt hR.le
  have hT2 : T^2 = r := Real.sq_sqrt hr.le
  have hTS : T ≤ 2*S := by nlinarith only [hRlo,hS2,hT2,hS,hT]
  have hST : S ≤ 2*T := by nlinarith only [hRhi,hS2,hT2,hS,hT]
  have hrS : r/S ≤ 2*T := by
    apply (div_le_iff₀ hS).2
    nlinarith only [mul_le_mul_of_nonneg_left hTS hT.le,hT2]
  have hrR : r/S^2 ≤ 3 := by
    apply (div_le_iff₀ (sq_pos_of_pos hS)).2
    linarith only [hRlo,hS2]
  have hrSS : r^2/S^3 ≤ 6*T := by
    calc
      _ = (r/S)*(r/S^2) := by field_simp
      _ ≤ (2*T)*3 := mul_le_mul hrS hrR (by positivity) (by positivity)
      _ = _ := by ring
  have t1 : |Fv/(2*S)| ≤ C*E*T*Y := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    calc
      _ ≤ (C*E*r*Y)/(2*S) := div_le_div_of_nonneg_right hFv (by positivity)
      _ = C*E*Y*(r/S)/2 := by field_simp
      _ ≤ C*E*Y*(2*T)/2 := by gcongr
      _ = _ := by ring
  have t2 : |F*rv/(4*S^3)| ≤ 2*C*E*T*Y := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*S^3)]
    calc
      _ ≤ ((C*E*r^2*Z)*1)/(4*S^3) := by gcongr
      _ = C*E*Z*(r^2/S^3)/4 := by field_simp
      _ ≤ C*E*Y*(6*T)/4 := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ C*E*T*Y by positivity]
  have t3a : B/(r^2*V)*Q*S*|f| ≤ 2*B*C*E*T*Y := by
    calc
      _ ≤ B/(r^2*V)*Q*S*(C*E*r^2*Z*V) := by gcongr
      _ = B*C*E*S*(Z*Q) := by field_simp
      _ ≤ B*C*E*(2*T)*Y := by gcongr
      _ = _ := by ring
  have t3b : B/r^3*S*|f| ≤ 2*B*C*E*T*Y := by
    calc
      _ ≤ B/r^3*S*(C*E*r^3*Z) := by gcongr
      _ = B*C*E*S*Z := by field_simp
      _ ≤ B*C*E*(2*T)*Y := by gcongr
      _ = _ := by ring
  have t3 : |Pv*(S*f)| ≤ 4*B*C*E*T*Y := by
    rw [abs_mul,abs_mul,abs_of_pos hS]
    have H := mul_le_mul_of_nonneg_right hPv (show 0 ≤ S*|f| by positivity)
    nlinarith only [H,t3a,t3b]
  have t4a : B/r^2*(|rv| * |f|/(2*S)) ≤ B*C*E*T*Y := by
    calc
      _ ≤ B/r^2*(1*(C*E*r^3*Z)/(2*S)) := by gcongr
      _ = B*C*E*Z*(r/S)/2 := by field_simp
      _ ≤ B*C*E*Y*(2*T)/2 := by gcongr
      _ = _ := by ring
  have t4b : B/r^2*(S*|fv|) ≤ 2*B*C*E*T*Y := by
    calc
      _ ≤ B/r^2*(S*(C*E*r^2*Z)) := by gcongr
      _ = B*C*E*S*Z := by field_simp
      _ ≤ B*C*E*(2*T)*Y := by gcongr
      _ = _ := by ring
  have t4 : |P*(rv*f/(2*S)+S*fv)| ≤ 3*B*C*E*T*Y := by
    rw [abs_mul]
    have ht := abs_add_le (rv*f/(2*S)) (S*fv)
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*S),
      abs_mul,abs_of_pos hS] at ht
    have H := mul_le_mul hP ht (abs_nonneg _) (by positivity : 0 ≤ B/r^2)
    nlinarith only [H,t4a,t4b]
  have H0 := abs_add_le (Fv/(2*S)-F*rv/(4*S^3)+Pv*(S*f))
    (P*(rv*f/(2*S)+S*fv))
  have H1 := abs_add_le (Fv/(2*S)-F*rv/(4*S^3)) (Pv*(S*f))
  have H2 := abs_sub (Fv/(2*S)) (F*rv/(4*S^3))
  change W = Fv/(2*S)-F*rv/(4*S^3)+Pv*(S*f)+
    P*(rv*f/(2*S)+S*fv) at hW
  rw [← hW] at H0
  change |W| ≤ (3+7*B)*C*E*T*Y
  nlinarith only [H0,H1,H2,t1,t2,t3,t4]

/-- Graph node RR-63-DC2 (RR-63D-C2, equation 3.4.1): the four-term
majorant applies to the actual within-domain third jet of the weighted
scalar difference. The exponent comparison uses precisely theta <= 1/2.
Potential and scalar majorants remain explicit analytic supplier inputs;
this theorem does not claim they have been instantiated from the graph. -/
theorem rr63Dc2_weightedCommutedBound {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L eps s theta E B C : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : 0 < r p) (hRlo : r p/3 ≤ rE p) (hRhi : rE p ≤ 3*r p)
    (hX : 1 ≤ |p.1/p.2|) (ht : theta ≤ 1/2)
    (hv : p.2 ≠ 0) (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let f := scalarDifference phi phiE eps
    let w := fun q => Real.sqrt (rE q)*f q
    let F := scalarDifferenceForcing D r rE phi eps
    let P := fun q => (L/4)*OE q-
      partialU D rE q*partialV D rE q/(4*(rE q)^2)
    let Z := |p.2|⁻¹ * |p.1/p.2|^(s-1/2+theta)
    let Y := |p.2|⁻¹ * |p.1/p.2|^(s+theta)
    let Q := |p.1/p.2|^theta
    |partialV D rE p| ≤ 1 →
    |F p| ≤ C*E*(r p)^2*Z →
    |partialV D F p| ≤ C*E*r p*Y →
    |f p| ≤ C*E*(r p)^3*Z →
    |f p| ≤ C*E*(r p)^2*Z*|p.2| →
    |partialV D f p| ≤ C*E*(r p)^2*Z →
    |P p| ≤ B/(r p)^2 →
    |partialV D P p| ≤ B/((r p)^2*|p.2|)*Q+B/(r p)^3 →
    |partialU D (partialV D (partialV D w)) p| ≤
      (3+7*B)*C*E*Real.sqrt (r p)*Y := by
  intro f w F P Z Y Q hrv hF hFv hf3 hf2 hfv hP hPv
  have hR : 0 < rE p := by linarith only [hr,hRlo]
  have hXZ : 0 < |p.1/p.2| := lt_of_lt_of_le (by norm_num) hX
  have hZY : Z ≤ Y := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hZQ : Z*Q ≤ Y := by
    change (|p.2|⁻¹ * |p.1/p.2|^(s-1/2+theta))*|p.1/p.2|^theta ≤ _
    rw [mul_assoc,← Real.rpow_add hXZ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht])
  have dr := he.2.2.2.1.differentiableOn (by norm_num) p hp
  have hf : ContDiffOn ℝ 3 f D := he.2.2.2.2.1.sub
    (contDiffOn_const.mul hs.2.2.2.2.1)
  have df := hf.differentiableOn (by norm_num) p hp
  have hwV : partialV D w p = partialV D rE p*f p/(2*Real.sqrt (rE p))+
      Real.sqrt (rE p)*partialV D f p := by
    rw [partialV_mul (hs.2.1 p hp) (dr.sqrt hR.ne') df,
      Rij276.partialV_sqrt (hs.2.1 p hp) dr hR.ne']
    ring
  have H := RrChainB.rr63Dc2_weightedCommuted hs he (eps := eps) hp hpi hR
  change partialU D (partialV D (partialV D w)) p =
    partialV D F p/(2*Real.sqrt (rE p))-
      F p*partialV D rE p/(4*(Real.sqrt (rE p))^3)+
      partialV D P p*(Real.sqrt (rE p)*f p)+P p*partialV D w p at H
  rw [hwV] at H
  exact rr63Dc2_fourTermBound hr hRlo hRhi hE
    (by dsimp [Z]; positivity) (by dsimp [Y]; positivity)
    (by dsimp [Q]; positivity) (abs_pos.mpr hv) hB hC hZY hZQ
    hrv hF hFv hf3 hf2 hfv hP hPv H

end CriticalCollapse.Prio7
