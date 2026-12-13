module

public import CriticalCollapse.Proofs.RrChainB.DeltaCommuted

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps RrChainB

/-- Graph node RR-63-DB (RR-63D-64C1 §1.4).
The weighted scalar equation gives a two-term majorant from the
first radius forcing, the C0 scalar estimate and a bounded lapse product.
This form can be integrated on clipped segments in both null directions. -/
theorem rr63Db_weightedFirstWaveBound {D : Set (ℝ × ℝ)}
    {O r f OE R fE : ℝ × ℝ → ℝ} {L eps A E M d δ : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r f)
    (he : IsDoubleNullSolution 3 L D OE R fE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < R p)
    (heps : 0 ≤ eps) (hA : 0 ≤ A) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hF : |scalarDifferenceForcing D r R f eps p| ≤ A*eps*R p*|p.1/p.2|^d)
    (hf : |scalarDifference f fE eps p| ≤ E*eps*R p*|p.1|^δ)
    (hO : (R p)^2*OE p ≤ M)
    (hU : |partialU D R p| ≤ 1) (hV : |partialV D R p| ≤ 1) :
    |partialU D (partialV D (fun q => Real.sqrt (R q)*scalarDifference f fE eps q)) p| ≤
      (A/2)*eps*Real.sqrt (R p)*|p.1/p.2|^d+
        (E*(|L| *M+1)/4)*eps*|p.1|^δ/Real.sqrt (R p) := by
  let y := Real.sqrt (R p)
  let U := |p.1|^δ
  let X := |p.1/p.2|^d
  let g := scalarDifference f fE eps p
  let F := scalarDifferenceForcing D r R f eps p
  have hy : 0 < y := Real.sqrt_pos.mpr hr
  have hy2 : y^2 = R p := Real.sq_sqrt hr.le
  have hyabs := abs_of_pos hy
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hO0 := he.2.2.2.2.2.1 p hp
  have hsum : |F/(2*y)+(L/4)*OE p*y*g-g*partialU D R p*partialV D R p/(4*y^3)| ≤
      |F/(2*y)|+|(L/4)*OE p*y*g|+|g*partialU D R p*partialV D R p/(4*y^3)| :=
    (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have h1 : |F/(2*y)| ≤ (A/2)*eps*y*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*y)]
    apply (div_le_iff₀ (by positivity : 0 < 2*y)).2
    calc
      |F| ≤ A*eps*R p*X := hF
      _ = (A/2)*eps*y*X*(2*y) := by rw [← hy2]; ring
  have h2 : |(L/4)*OE p*y*g| ≤ (E*(|L| *M)/4)*eps*U/y := by
    rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos hO0,hyabs]
    apply (le_div_iff₀ hy).2
    calc
      _ ≤ |L| /4*OE p*y*(E*eps*R p*U)*y := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) hy.le
      _ = (E*|L| /4)*eps*U*((R p)^2*OE p) := by
        calc
          _ = (E*|L| /4)*eps*U*(y^2*R p*OE p) := by ring
          _ = _ := by rw [hy2]; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hO (show 0 ≤ (E*|L| /4)*eps*U by positivity)
          using 1 <;> ring
  have h3 : |g*partialU D R p*partialV D R p/(4*y^3)| ≤ E/4*eps*U/y := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*y^3)]
    apply (div_le_div_iff₀ (by positivity : 0 < 4*y^3) hy).2
    calc
      _ ≤ ((E*eps*R p*U)*1*1)*y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hf hU (abs_nonneg _) (by positivity)) hV (abs_nonneg _) (by positivity)) hy.le
      _ = E/4*eps*U*(4*y^3) := by rw [← hy2]; ring
  rw [rr63Db_weightedWave hs he hp hr]
  change |F/(2*y)+(L/4)*OE p*y*g-g*partialU D R p*partialV D R p/(4*y^3)| ≤ _
  exact hsum.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by
    change _ = (A/2)*eps*y*X+(E*(|L| *M+1)/4)*eps*U/y
    ring))

end CriticalCollapse.Prio7
