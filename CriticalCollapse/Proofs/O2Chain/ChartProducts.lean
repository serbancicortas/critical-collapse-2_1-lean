module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-MJ (RR-O2 §4.3): the background V Jacobian cancels
the actual pushed-forward V derivative. This is the pointwise identity
underlying phi_u phi_v dv = phi_u phi_V dV. -/
theorem o2Mj_chartDensity
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 0 < n) (c : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hv : p.2 < 0) :
    (1 / (2 * (n : ℝ))) * |p.2| ^ (1 / (2 * (n : ℝ)) - 1) *
      chartVPartial n (c ^ 2) D f p = partialV D f p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < |p.2| := abs_pos.mpr hv.ne
  unfold chartVPartial
  calc
    _ = ((1 / (2 * (n : ℝ))) * (2 * (n : ℝ))) *
        (|p.2| ^ (1 / (2 * (n : ℝ)) - 1) * |p.2| ^ (c ^ 2)) * partialV D f p := by ring
    _ = partialV D f p := by
      rw [← Real.rpow_add ht0, hc, show 1 / (2 * (n : ℝ)) - 1 +
        (1 - 1 / (2 * (n : ℝ))) = 0 by ring, Real.rpow_zero]
      field_simp

/-- Graph node O2-MJ (RR-O2 §4.3): the actual epsilon-chart conversion
factor is lambda=(n/n_epsilon)exp(-L), with exactly the source sign of L. -/
theorem o2Mj_chartTransfer
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 4 ≤ n) (c ε : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : p.2 < 0) :
    let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|)
    chartVPartial n (c ^ 2) D f p =
      ((n : ℝ) / ne * Real.exp (-L)) *
        chartVPartial ne (((1 - ε) * c) ^ 2) D f p := by
  intro ne L
  have hne := (o2C2w_logChartRatio n hn c ε hc hε hε1).1
  have ht0 : 0 < |p.2| := abs_pos.mpr hv.ne
  have hexp : Real.exp (-L) = |p.2| ^ (c ^ 2 - ((1 - ε) * c) ^ 2) := by
    rw [Real.rpow_def_of_pos ht0]
    congr 1
    dsimp [L]
    rw [one_div, Real.log_inv]
    ring
  unfold chartVPartial
  rw [hexp]
  calc
    _ = 2 * (n : ℝ) *
        (|p.2| ^ (c ^ 2 - ((1 - ε) * c) ^ 2) * |p.2| ^ (((1 - ε) * c) ^ 2)) *
          partialV D f p := by rw [← Real.rpow_add ht0, sub_add_cancel]
    _ = _ := by field_simp [(show 0 < ne from hne).ne']

/-- Graph node O2-MJ (RR-O2 §4.3, exact scalar decomposition):
the same-point source product splits into T1--T4 in the background chart,
with actual within-domain partials and the exact epsilon-chart factor.
No decomposition identity is introduced as a hypothesis. -/
theorem o2Mj_scalarProductDecomposition
    {D : Set (ℝ × ℝ)} {φ φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 4 ≤ n) (c ε : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : p.2 < 0) :
    let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|)
    let lam := (n : ℝ) / ne * Real.exp (-L)
    let δu := partialU D φe p - (1 - ε) * partialU D φ p
    let δV := chartVPartial ne (((1 - ε) * c) ^ 2) D φe p -
      (1 - ε) * chartVPartial n (c ^ 2) D φ p
    partialU D φe p * partialV D φe p - partialU D φ p * partialV D φ p =
      (1 / (2 * (n : ℝ))) * |p.2| ^ (1 / (2 * (n : ℝ)) - 1) *
        ((lam * (1 - ε) ^ 2 - 1) * partialU D φ p * chartVPartial n (c ^ 2) D φ p +
          lam * ((1 - ε) * partialU D φ p * δV +
            (1 - ε) * δu * chartVPartial n (c ^ 2) D φ p + δu * δV)) := by
  intro ne L lam δu δV
  have hn0 : 0 < n := by omega
  have htransfer := o2Mj_chartTransfer n hn c ε hc hε hε1 hv (D := D) (f := φe)
  change chartVPartial n (c ^ 2) D φe p = lam *
    chartVPartial ne (((1 - ε) * c) ^ 2) D φe p at htransfer
  have hφ := o2Mj_chartDensity n hn0 c hc hv (D := D) (f := φ)
  have hφe := o2Mj_chartDensity n hn0 c hc hv (D := D) (f := φe)
  rw [htransfer] at hφe
  calc
    _ = (1 / (2 * (n : ℝ))) * |p.2| ^ (1 / (2 * (n : ℝ)) - 1) *
        (partialU D φe p * (lam * chartVPartial ne (((1 - ε) * c) ^ 2) D φe p) -
          partialU D φ p * chartVPartial n (c ^ 2) D φ p) := by
      rw [← hφe, ← hφ]
      ring
    _ = _ := by dsimp [δu, δV]; ring

/-- Graph node O2-MJ (RR-O2 §4.3, T1): the actual chart factor has
the uniform source bound C epsilon (1+log(1/|v|)). Its sign, magnitude,
and cancellation at epsilon=0 follow from the exact source n_epsilon. -/
theorem o2Mj_chartCoefficient
    (n : ℕ) (hn : 4 ≤ n) (c ε v : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hv : v < 0) (hv1 : |v| ≤ 1) :
    let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)
    let lam := (n : ℝ) / ne * Real.exp (-L)
    0 ≤ lam ∧ lam ≤ 1 + 4 * (n : ℝ) * ε ∧
      |lam * (1 - ε) ^ 2 - 1| ≤
        (4 * (n : ℝ) + 4) * ε * (1 + Real.log (1 / |v|)) := by
  intro ne L lam
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hq := o2J2_positiveGap n hn c hc
  have hv0 : 0 < |v| := abs_pos.mpr hv.ne
  have hell : 0 ≤ Real.log (1 / |v|) :=
    Real.log_nonneg ((le_div_iff₀ hv0).mpr (by simpa using hv1))
  have htwo : 0 ≤ 2 - ε := by linarith only [hε1]
  have heprod : 0 ≤ ε * (2 - ε) := mul_nonneg hε htwo
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hbase : 2 * (n : ℝ) * (1 - c ^ 2) = 1 := by
    rw [hc]
    field_simp
    <;> ring
  let Z := 2 * (n : ℝ) * ε * (2 - ε) * c ^ 2
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hratio : (n : ℝ) / ne = 1 + Z := by
    dsimp [ne, Z]
    rw [one_div, div_inv_eq_mul]
    nlinarith only [hbase]
  have hZbound : Z ≤ 4 * (n : ℝ) * ε := by
    have he : ε * (2 - ε) ≤ 2 * ε := by nlinarith
    have hqmul := mul_le_mul_of_nonneg_left hq.2.1.le heprod
    simp only [mul_one] at hqmul
    have hh := mul_le_mul_of_nonneg_left (hqmul.trans he) (by positivity : 0 ≤ 2 * (n : ℝ))
    dsimp [Z]
    nlinarith only [hh]
  have he0 : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
  have he1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL])
  have heL : |Real.exp (-L) - 1| ≤ L := by
    rw [abs_of_nonpos (by linarith only [he1])]
    linarith only [Real.add_one_le_exp (-L)]
  have hLam : lam = (1 + Z) * Real.exp (-L) := by dsimp [lam]; rw [hratio]
  have hLam0 : 0 ≤ lam := by rw [hLam]; positivity
  have hLam1 : lam ≤ 1 + Z := by
    rw [hLam]
    exact (mul_le_mul_of_nonneg_left he1 (by linarith only [hZ])).trans_eq (mul_one _)
  have hLamdiff : |lam - 1| ≤ Z + L := by
    calc
      _ = |Z * Real.exp (-L) + (Real.exp (-L) - 1)| := by rw [hLam]; congr 1; ring
      _ ≤ |Z * Real.exp (-L)| + |Real.exp (-L) - 1| := abs_add_le _ _
      _ ≤ Z + L := by
        rw [abs_of_nonneg (mul_nonneg hZ he0)]
        exact add_le_add ((mul_le_mul_of_nonneg_left he1 hZ).trans_eq (mul_one _)) heL
  have hs0 : 0 ≤ (1 - ε) ^ 2 := sq_nonneg _
  have hs1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
  have hsdiff : |(1 - ε) ^ 2 - 1| ≤ 2 * ε := by
    rw [abs_of_nonpos (by linarith only [hs1])]
    nlinarith only [sq_nonneg ε]
  have hcoeff : |lam * (1 - ε) ^ 2 - 1| ≤ Z + L + 2 * ε := by
    calc
      _ = |(lam - 1) * (1 - ε) ^ 2 + ((1 - ε) ^ 2 - 1)| := by congr 1; ring
      _ ≤ |(lam - 1) * (1 - ε) ^ 2| + |(1 - ε) ^ 2 - 1| := abs_add_le _ _
      _ ≤ Z + L + 2 * ε := by
        rw [abs_mul, abs_of_nonneg hs0]
        exact add_le_add ((mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)).trans
          (by simpa using hLamdiff)) hsdiff
  have hLbound : L ≤ 2 * ε * Real.log (1 / |v|) := by
    have hqmul := mul_le_mul_of_nonneg_left hq.2.1.le heprod
    simp only [mul_one] at hqmul
    have hh := mul_le_mul_of_nonneg_right (hqmul.trans (by nlinarith : ε * (2 - ε) ≤ 2 * ε)) hell
    exact hh
  refine ⟨hLam0, hLam1.trans (by linarith only [hZbound]), ?_⟩
  have hlogterm : 0 ≤ 4 * (n : ℝ) * ε * Real.log (1 / |v|) := by positivity
  have hextra : 0 ≤ 2 * ε * Real.log (1 / |v|) := by positivity
  nlinarith only [hcoeff, hZbound, hLbound, hε, hlogterm, hextra]

end CriticalCollapse.O2Chain
