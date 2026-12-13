module

public import CriticalCollapse.Proofs.RrChainB.DeltaCommuted

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2, Lemma F (RR-63D-C2 §3.2): all five terms
of the differentiated forcing obey one uniform bound. The inputs are
explicit analytic majorants, not named predecessor conclusions. In the
source application U=|u|, V=|v|, X=U/V, P=X^(c²+theta),
H=X^(-1/2), J=X^(-3/2), and S=X^c². The non-improved radius
bounds in terms two and four avoid an extra X^(1/2) loss. -/
theorem rr63Dc2_forcingMajorant
    {r U V X P H J S B E CS dr drv dru druv drvv
      fu fv fuv fvv fuvv Fv : ℝ}
    (hr : 0 < r) (hV : 0 < V) (hX : 0 < X) (hU : U = V*X)
    (hrU : r ≤ U) (hB : 0 ≤ B) (hE : 0 ≤ E) (hCS : 0 ≤ CS)
    (hP : 1 ≤ P) (hH1 : H ≤ 1) (hJ : 0 ≤ J)
    (hXH : X*H ≤ P) (hXJ : X^2*J ≤ P)
    (hsmall : r*U*S ≤ CS)
    (hdr : |dr| ≤ B*E*r^2*U) (hdrv : |drv| ≤ B*E*r^2*P)
    (hdru : |dru| ≤ B*E*r*U) (hdruv : |druv| ≤ B*E*r*P)
    (hdrvv : |drvv| ≤ B*E*r*(X*P))
    (hfu : |fu| ≤ B/U) (hfv : |fv| ≤ B/V*H)
    (hfuv : |fuv| ≤ B/r/V*H)
    (hfvv : |fvv| ≤ B*(V⁻¹^2*H+r/V*S))
    (hfuvv : |fuvv| ≤ B*(V⁻¹^3*J+V⁻¹*S))
    (heq : -Fv = 3*drv*fuv+2*dr*fuvv+druv*fv+dru*fvv+drvv*fu) :
    |Fv| ≤ (8+3*CS)*B^2*E*r/V*P := by
  have hUpos : 0 < U := by rw [hU]; positivity
  have hP0 : 0 ≤ P := by linarith only [hP]
  let T := B^2*E*r/V*P
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hCSmul : CS ≤ CS*P := by nlinarith only [hP,hCS]
  have hx2 : r*U/V^2 ≤ X^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hV)).2
    have hm := mul_le_mul_of_nonneg_right hrU hUpos.le
    rw [hU] at hm ⊢
    nlinarith only [hm]
  have hpart : r*U/V^2*J+r*U*S ≤ (1+CS)*P := by
    have hj := (mul_le_mul_of_nonneg_right hx2 hJ).trans hXJ
    nlinarith only [hj,hsmall,hCSmul]
  have hpart' : U/V*H+r*U*S ≤ (1+CS)*P := by
    have huq : U/V = X := by rw [hU]; field_simp
    rw [huq]
    nlinarith only [hXH,hsmall,hCSmul]
  have t1 : |drv*fuv| ≤ T := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r^2*P)*(B/r/V*H) :=
        mul_le_mul hdrv hfuv (abs_nonneg _) (by positivity)
      _ = T*H := by dsimp [T]; field_simp
      _ ≤ T := by nlinarith only [hH1,hT]
  have t2 : |dr*fuvv| ≤ (1+CS)*T := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r^2*U)*(B*(V⁻¹^3*J+V⁻¹*S)) :=
        mul_le_mul hdr hfuvv (abs_nonneg _) (by positivity)
      _ = (B^2*E*r/V)*(r*U/V^2*J+r*U*S) := by field_simp
      _ ≤ (B^2*E*r/V)*((1+CS)*P) :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
      _ = _ := by dsimp [T]; ring
  have t3 : |druv*fv| ≤ T := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r*P)*(B/V*H) :=
        mul_le_mul hdruv hfv (abs_nonneg _) (by positivity)
      _ = T*H := by dsimp [T]; ring
      _ ≤ T := by nlinarith only [hH1,hT]
  have t4 : |dru*fvv| ≤ (1+CS)*T := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r*U)*(B*(V⁻¹^2*H+r/V*S)) :=
        mul_le_mul hdru hfvv (abs_nonneg _) (by positivity)
      _ = (B^2*E*r/V)*(U/V*H+r*U*S) := by field_simp
      _ ≤ (B^2*E*r/V)*((1+CS)*P) :=
        mul_le_mul_of_nonneg_left hpart' (by positivity)
      _ = _ := by dsimp [T]; ring
  have t5 : |drvv*fu| ≤ T := by
    rw [abs_mul]
    calc
      _ ≤ (B*E*r*(X*P))*(B/U) :=
        mul_le_mul hdrvv hfu (abs_nonneg _) (by positivity)
      _ = T := by dsimp [T]; rw [hU]; field_simp
  have hsum := abs_add_le (3*drv*fuv+2*dr*fuvv+druv*fv+dru*fvv) (drvv*fu)
  have hsplit := abs_add_le (3*drv*fuv+2*dr*fuvv+druv*fv) (dru*fvv)
  have ha := abs_add_le (3*drv*fuv+2*dr*fuvv) (druv*fv)
  have hb := abs_add_le (3*drv*fuv) (2*dr*fuvv)
  have hc : |3*drv*fuv| = 3*|drv*fuv| := by rw [show 3*drv*fuv = 3*(drv*fuv) by ring,abs_mul]; norm_num
  have hd : |2*dr*fuvv| = 2*|dr*fuvv| := by rw [show 2*dr*fuvv = 2*(dr*fuvv) by ring,abs_mul]; norm_num
  rw [← heq,abs_neg] at hsum
  rw [hc,hd] at hb
  have hout : |Fv| ≤ (8+3*CS)*T := by
    linarith only [hsum,hsplit,ha,hb,t1,t2,t3,t4,t5]
  dsimp [T] at hout
  convert hout using 1; ring

/-- Graph node RR-63-DC2, F1v (RR-63D-C2 §3.2): the forcing bound
for the actual frozen within-domain derivative, with precisely the source
real exponent c²+theta. The displayed analytic inputs are the background
and radius majorants used in Lemma F; they remain supplier obligations
when this helper is applied to the source family. -/
theorem rr63Dc2_forcingBoundOnDomain
    {D : Set (ℝ × ℝ)} {r rE phi : ℝ × ℝ → ℝ}
    {eps E B CS s theta : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (he : ContDiffOn ℝ 3 rE D) (hf : ContDiffOn ℝ 3 phi D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrp : 0 < r p) (hv : p.2 ≠ 0) (hX : 1 ≤ |p.1/p.2|)
    (hrU : r p ≤ |p.1|) (hs : 1/2 ≤ s+theta)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hCS : 0 ≤ CS)
    (hsmall : r p*|p.1| *|p.1/p.2|^s ≤ CS)
    (hdelta :
      |radiusDifference r rE p| ≤ B*E*(r p)^2*|p.1| ∧
      |partialV D (radiusDifference r rE) p| ≤ B*E*(r p)^2*|p.1/p.2|^(s+theta) ∧
      |partialU D (radiusDifference r rE) p| ≤ B*E*r p*|p.1| ∧
      |partialU D (partialV D (radiusDifference r rE)) p| ≤ B*E*r p*|p.1/p.2|^(s+theta) ∧
      |partialV D (partialV D (radiusDifference r rE)) p| ≤ B*E*r p*|p.1/p.2|^(s+1+theta))
    (hbackground :
      let f := fun q => (1-eps)*phi q
      |partialU D f p| ≤ B/|p.1| ∧
      |partialV D f p| ≤ B/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialU D (partialV D f) p| ≤ B/r p/|p.2| *|p.1/p.2|^(-1/2 : ℝ) ∧
      |partialV D (partialV D f) p| ≤ B*(|p.2|⁻¹^2*|p.1/p.2|^(-1/2 : ℝ)+r p/|p.2| *|p.1/p.2|^s) ∧
      |partialU D (partialV D (partialV D f)) p| ≤
        B*(|p.2|⁻¹^3*|p.1/p.2|^(-3/2 : ℝ)+|p.2|⁻¹*|p.1/p.2|^s)) :
    |partialV D (scalarDifferenceForcing D r rE phi eps) p| ≤
      (8+3*CS)*B^2*E*r p/|p.2| *|p.1/p.2|^(s+theta) := by
  let X := |p.1/p.2|
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hU : |p.1| = |p.2| *X := by
    dsimp [X]
    rw [abs_div]
    field_simp
  have hP : 1 ≤ X^(s+theta) :=
    Real.one_le_rpow hX (by linarith only [hs])
  have hH : X^(-1/2 : ℝ) ≤ 1 := by
    calc
      _ ≤ X^(0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hXH : X*X^(-1/2 : ℝ) ≤ X^(s+theta) := by
    calc
      _ = X^(1/2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one X]
        rw [← Real.rpow_add hx]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hs
  have hXJ : X^2*X^(-3/2 : ℝ) ≤ X^(s+theta) := by
    calc
      _ = X^(1/2 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hx]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hs
  have hpow : X^(s+1+theta) = X*X^(s+theta) := by
    rw [show s+1+theta = 1+(s+theta) by ring, Real.rpow_add hx, Real.rpow_one]
  obtain ⟨d0,dv,du,duv,dvv⟩ := hdelta
  change |partialV D (partialV D (radiusDifference r rE)) p| ≤ B*E*r p*X^(s+1+theta) at dvv
  rw [hpow] at dvv
  obtain ⟨bu,bv,buv,bvv,buvv⟩ := hbackground
  exact rr63Dc2_forcingMajorant hrp (abs_pos.mpr hv) hx hU hrU hB hE hCS
    hP hH (Real.rpow_nonneg (abs_nonneg _) _) hXH hXJ hsmall
    d0 dv du duv dvv bu bv buv bvv buvv
    (rr63Dc2_forcingDerivative hD hr he hf hp hpi)

end CriticalCollapse.RrChainB
