module

public import CriticalCollapse.Proofs.RrChainB.WeightedCommuted

@[expose] public section
namespace CriticalCollapse.Prio7

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.4): the potential
and its outgoing derivative have the two majorants needed in the
commuted equation, obtained from the metric/radius majorants and the
small geometric product r squared times X to the c squared. No lapse
anomaly derivative is an input. -/
theorem rr63Dc2_numericPotentialBounds
    {r R L O Ov ru rv ruv rvv V Q S CO CR CS : ℝ}
    (hr : 0 < r) (hRlo : r/3 ≤ R) (hV : 0 < V)
    (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hCO : 0 ≤ CO) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS)
    (hsmall : r^2*S ≤ CS)
    (hO : |O| ≤ CO*S) (hOv : |Ov| ≤ CO/V*S*Q)
    (hru : |ru| ≤ 1) (hrv : |rv| ≤ 1)
    (hruv : |ruv| ≤ CR*r*S) (hrvv : |rvv| ≤ CR/V*Q) :
    let B := |L| * CO*CS/4+9/4+9*CR/4+9*CR*CS/4+27/2
    |(L/4)*O-ru*rv/(4*R^2)| ≤ B/r^2 ∧
    |(L/4)*Ov-(ruv*rv+ru*rvv)/(4*R^2)+ru*rv^2/(2*R^3)| ≤
      B/(r^2*V)*Q+B/r^3 := by
  intro B
  have hR : 0 < R := by linarith only [hr,hRlo]
  have hrR : r ≤ 3*R := by linarith only [hRlo]
  have hinv2 : 1/R^2 ≤ 9/r^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hR) (sq_pos_of_pos hr)).2
    nlinarith only [hrR,hr,hR]
  have hinv3 : 1/R^3 ≤ 27/r^3 := by
    apply (div_le_div_iff₀ (pow_pos hR 3) (pow_pos hr 3)).2
    have H := pow_le_pow_left₀ hr.le hrR 3
    nlinarith only [H]
  have hSb : S ≤ CS/r^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hsmall]
  have t0 : |(L/4)*O| ≤ (|L| * CO*CS/4)/r^2 := by
    rw [abs_mul,abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ (|L|/4)*(CO*S) := by gcongr
      _ ≤ (|L|/4)*(CO*(CS/r^2)) := by gcongr
      _ = _ := by ring
  have t1 : |ru*rv/(4*R^2)| ≤ (9/4)/r^2 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*R^2)]
    calc
      _ ≤ (1*1)/(4*R^2) := by gcongr
      _ = (1/4)*(1/R^2) := by ring
      _ ≤ (1/4)*(9/r^2) := by gcongr
      _ = _ := by ring
  have ta : |(L/4)*Ov| ≤ (|L| * CO*CS/4)/(r^2*V)*Q := by
    rw [abs_mul,abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ (|L|/4)*(CO/V*S*Q) := by gcongr
      _ ≤ (|L|/4)*(CO/V*(CS/r^2)*Q) := by gcongr
      _ = _ := by field_simp
  have tb : |ruv*rv/(4*R^2)| ≤ (9*CR*CS/4)/r^3 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*R^2)]
    calc
      _ ≤ ((CR*r*S)*1)/(4*R^2) := by gcongr
      _ = (CR*r*S/4)*(1/R^2) := by ring
      _ ≤ (CR*r*(CS/r^2)/4)*(9/r^2) := by gcongr
      _ = _ := by field_simp
  have tc : |ru*rvv/(4*R^2)| ≤ (9*CR/4)/(r^2*V)*Q := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*R^2)]
    calc
      _ ≤ (1*(CR/V*Q))/(4*R^2) := by gcongr
      _ = (CR/V*Q/4)*(1/R^2) := by ring
      _ ≤ (CR/V*Q/4)*(9/r^2) := by gcongr
      _ = _ := by field_simp
  have td : |ru*rv^2/(2*R^3)| ≤ (27/2)/r^3 := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 2*R^3)]
    calc
      _ ≤ (1*1^2)/(2*R^3) := by gcongr
      _ = (1/2)*(1/R^3) := by ring
      _ ≤ (1/2)*(27/r^3) := by gcongr
      _ = _ := by ring
  have hBa : |L| * CO*CS/4+9*CR/4 ≤ B := by
    dsimp [B]
    have h0 : 0 ≤ CR*CS := mul_nonneg hCR hCS
    nlinarith only [h0]
  have hBb : 9*CR*CS/4+27/2 ≤ B := by
    dsimp [B]
    have h0 : 0 ≤ |L| * CO*CS := by positivity
    linarith only [h0,hCR]
  constructor
  · have H := abs_sub ((L/4)*O) (ru*rv/(4*R^2))
    have hb : |L| * CO*CS/4+9/4 ≤ B := by
      dsimp [B]
      have h0 : 0 ≤ CR*CS := mul_nonneg hCR hCS
      nlinarith only [h0,hCR]
    have H' : (|L| * CO*CS/4)/r^2+(9/4)/r^2 ≤ B/r^2 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hb (sq_nonneg r)
    linarith only [H,t0,t1,H']
  · have hid : (L/4)*Ov-(ruv*rv+ru*rvv)/(4*R^2)+ru*rv^2/(2*R^3) =
        ((L/4)*Ov-ruv*rv/(4*R^2))-ru*rvv/(4*R^2)+ru*rv^2/(2*R^3) := by ring
    rw [hid]
    have H0 := abs_add_le (((L/4)*Ov-ruv*rv/(4*R^2))-ru*rvv/(4*R^2))
      (ru*rv^2/(2*R^3))
    have H1 := abs_sub ((L/4)*Ov-ruv*rv/(4*R^2)) (ru*rvv/(4*R^2))
    have H2 := abs_sub ((L/4)*Ov) (ruv*rv/(4*R^2))
    have H3 : (|L| * CO*CS/4)/(r^2*V)*Q+(9*CR/4)/(r^2*V)*Q ≤
        B/(r^2*V)*Q := by
      rw [← add_mul,← add_div]
      gcongr
    have H4 : (9*CR*CS/4)/r^3+(27/2)/r^3 ≤ B/r^3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hBb (by positivity)
    linarith only [H0,H1,H2,ta,tb,tc,td,H3,H4]

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.4): potential
majorants for the actual source solution and its frozen within-domain
derivative. The numerical coefficient is fixed by the supplied uniform
metric, radius and geometric-product constants. -/
theorem rr63Dc2_potentialBoundsOnDomain {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L rho V Q S CO CR CS : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : 0 < rho) (hRlo : rho/3 ≤ r p) (hV : 0 < V)
    (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hCO : 0 ≤ CO) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS)
    (hsmall : rho^2*S ≤ CS)
    (hO : |O p| ≤ CO*S) (hOv : |partialV D O p| ≤ CO/V*S*Q)
    (hru : |partialU D r p| ≤ 1) (hrv : |partialV D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ CR*rho*S)
    (hrvv : |partialV D (partialV D r) p| ≤ CR/V*Q) :
    let B := |L| * CO*CS/4+9/4+9*CR/4+9*CR*CS/4+27/2
    let P := fun q => (L/4)*O q-
      partialU D r q*partialV D r q/(4*(r q)^2)
    |P p| ≤ B/rho^2 ∧
      |partialV D P p| ≤ B/(rho^2*V)*Q+B/rho^3 := by
  intro B P
  have hR : 0 < r p := by linarith only [hr,hRlo]
  have H := rr63Dc2_numericPotentialBounds (L := L) hr hRlo hV hQ hS hCO hCR hCS
    hsmall hO hOv hru hrv hruv hrvv
  refine ⟨H.1,?_⟩
  change |partialV D (fun q => (L/4)*O q-
    partialU D r q*partialV D r q/(4*(r q)^2)) p| ≤ _
  rw [RrChainB.rr63Dc2_potentialDerivative hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hp hpi
    (hs.2.2.1.differentiableOn (by norm_num) p hp) hR.ne']
  exact H.2

end CriticalCollapse.Prio7
