module

public import CriticalCollapse.Proofs.RrChainB.ScalarCommuted

@[expose] public section
namespace CriticalCollapse.Prio7
open Set RiEps

/-- Graph node RR-63-DC2, D3uvv (RR-63D-C2, section 3.7):
the commuted scalar equation gives the mixed third derivative without
an extra X to the one-half loss. The non-improved incoming scalar jet
is retained in the final term, exactly as the source requires. -/
theorem rr63Dc2_mixedThirdMajorant
    {r R U H S E Z Y C CR CS rv ru ruv rvv A B Fv J K T : ℝ}
    (hr : 0 < r) (hR : r/3 ≤ R)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS)
    (hZY : Z ≤ Y) (hsmall : r^2*S ≤ CS) (hUH : U*H ≤ 1)
    (hrv : |rv| ≤ 1) (hru : |ru| ≤ 1)
    (hruv : |ruv| ≤ CR*r*S) (hrvv : |rvv| ≤ CR*r*U*Y)
    (hA : |A| ≤ C*E*r^2*Z) (hB : |B| ≤ C*E*H)
    (hFv : |Fv| ≤ C*E*r*Y) (hJ : |J| ≤ C*E*r*Z)
    (hK : |K| ≤ C*E*r*Y)
    (heq : 2*R*T = Fv-3*rv*J-ruv*A-ru*K-rvv*B) :
    |T| ≤ (3/2)*(5+CR*CS+CR)*C*E*Y := by
  have hRpos : 0 < R := by linarith only [hr,hR]
  have t1 : |3*rv*J| ≤ 3*C*E*r*Y := by
    rw [show 3*rv*J = 3*(rv*J) by ring,abs_mul,abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc
      _ ≤ 3*(1*(C*E*r*Z)) := by gcongr
      _ ≤ 3*(1*(C*E*r*Y)) := by gcongr
      _ = _ := by ring
  have t2 : |ruv*A| ≤ CR*CS*C*E*r*Y := by
    rw [abs_mul]
    calc
      _ ≤ (CR*r*S)*(C*E*r^2*Z) :=
        mul_le_mul hruv hA (abs_nonneg _) (by positivity)
      _ = CR*C*E*r*(r^2*S)*Z := by ring
      _ ≤ CR*C*E*r*CS*Y := by gcongr
      _ = _ := by ring
  have t3 : |ru*K| ≤ C*E*r*Y := by
    rw [abs_mul]
    exact (mul_le_mul hru hK (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have t4 : |rvv*B| ≤ CR*C*E*r*Y := by
    rw [abs_mul]
    calc
      _ ≤ (CR*r*U*Y)*(C*E*H) :=
        mul_le_mul hrvv hB (abs_nonneg _) (by positivity)
      _ = CR*C*E*r*Y*(U*H) := by ring
      _ ≤ CR*C*E*r*Y*1 := by gcongr
      _ = _ := mul_one _
  have H0 := abs_sub (Fv-3*rv*J-ruv*A-ru*K) (rvv*B)
  have H1 := abs_sub (Fv-3*rv*J-ruv*A) (ru*K)
  have H2 := abs_sub (Fv-3*rv*J) (ruv*A)
  have H3 := abs_sub Fv (3*rv*J)
  rw [← heq,abs_mul,abs_of_pos (by positivity : 0 < 2*R)] at H0
  have Hsum : 2*R*|T| ≤ (5+CR*CS+CR)*C*E*r*Y := by
    nlinarith only [H0,H1,H2,H3,hFv,t1,t2,t3,t4]
  have Hlo : (2*r/3)*|T| ≤ 2*R*|T| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg T)
    linarith only [hR]
  have Hfin : (2*r/3)*|T| ≤ (2*r/3)*((3/2)*(5+CR*CS+CR)*C*E*Y) := by
    calc
      _ ≤ (5+CR*CS+CR)*C*E*r*Y := Hlo.trans Hsum
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*r/3)).mp Hfin

/-- Graph node RR-63-DC2, D3uvv (RR-63D-C2, section 3.7):
the quantitative mixed third-jet estimate for the actual source fields.
The commuted equation is derived from both solutions rather than assumed.
The explicit numerical weights and bounds remain analytic suppliers. -/
theorem rr63Dc2_scalarThirdBound {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ}
    {L eps U H S E Z Y C CR CS : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : 0 < r p) (hR : r p/3 ≤ rE p)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS)
    (hZY : Z ≤ Y) (hsmall : (r p)^2*S ≤ CS) (hUH : U*H ≤ 1)
    (hrv : |partialV D rE p| ≤ 1) (hru : |partialU D rE p| ≤ 1)
    (hruv : |partialU D (partialV D rE) p| ≤ CR*r p*S)
    (hrvv : |partialV D (partialV D rE) p| ≤ CR*r p*U*Y) :
    let f := scalarDifference phi phiE eps
    let F := scalarDifferenceForcing D r rE phi eps
    |partialV D f p| ≤ C*E*(r p)^2*Z →
    |partialU D f p| ≤ C*E*H →
    |partialV D F p| ≤ C*E*r p*Y →
    |partialU D (partialV D f) p| ≤ C*E*r p*Z →
    |partialV D (partialV D f) p| ≤ C*E*r p*Y →
    |partialU D (partialV D (partialV D f)) p| ≤
      (3/2)*(5+CR*CS+CR)*C*E*Y := by
  intro f F hA hB hFv hJ hK
  exact rr63Dc2_mixedThirdMajorant hr hR hU hH hS hE hZ hY hC hCR hCS
    hZY hsmall hUH hrv hru hruv hrvv hA hB hFv hJ hK
    (RrChainB.rr63Dc2_scalarCommuted hs he (eps := eps) hp hpi)

end CriticalCollapse.Prio7
