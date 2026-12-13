module

public import CriticalCollapse.Proofs.O2Chain.ExponentMargins
public import CriticalCollapse.Proofs.O2Chain.WeakBounds
public import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph nodes O2-ID and O2-C2w (arXiv v1 L.2644; RR-O2 §0, §7.1):
the pushforward null derivative for `V=-|v|^(1/(2m))`, with
`q=1-1/(2m)`, expressed in the original v chart. -/
noncomputable def chartVPartial (m q : ℝ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * m * |p.2| ^ q * partialV D f p

/-- Graph nodes O2-ID and O2-C2w (RR-O2 §0; RR64D-CLOSE §2.2):
the exact source definition of n-epsilon gives the uniform logarithmic
Jacobian estimate, with coefficient 4n. -/
theorem o2C2w_logChartRatio (n : ℕ) (hn : 4 ≤ n) (c ε : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let nε := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    0 < nε ∧ |Real.log (nε / (n : ℝ))| ≤ 4 * (n : ℝ) * ε := by
  intro nε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hq := o2J2_positiveGap n hn c hc
  have he : 0 ≤ ε * (2 - ε) := mul_nonneg hε (by linarith)
  have hbase : 2 * (n : ℝ) * (1 - c ^ 2) = 1 := by
    rw [hc]
    field_simp
    <;> ring
  have hdeneq : 2 * (1 - ((1 - ε) * c) ^ 2) * (n : ℝ) =
      1 + 2 * (n : ℝ) * ε * (2 - ε) * c ^ 2 := by nlinarith [hbase]
  have hdenpos : 0 < 1 + 2 * (n : ℝ) * ε * (2 - ε) * c ^ 2 := by
    have h := mul_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))
      (mul_nonneg he (sq_nonneg c))
    nlinarith
  have hpos : 0 < 2 * (1 - ((1 - ε) * c) ^ 2) := by
    exact (mul_pos_iff_of_pos_right hn0).mp (hdeneq ▸ hdenpos)
  have hratio : nε / (n : ℝ) = 1 / (1 + 2 * (n : ℝ) * ε * (2 - ε) * c ^ 2) := by
    dsimp only [nε]
    rw [div_div, hdeneq]
  have hlog0 : 0 ≤ Real.log (1 + 2 * (n : ℝ) * ε * (2 - ε) * c ^ 2) := by
    apply Real.log_nonneg
    have h := mul_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))
      (mul_nonneg he (sq_nonneg c))
    nlinarith
  refine ⟨one_div_pos.mpr hpos, ?_⟩
  rw [hratio, one_div, Real.log_inv, abs_neg, abs_of_nonneg hlog0]
  have hlog := Real.log_le_sub_one_of_pos hdenpos
  have hqe : ε * (2 - ε) * c ^ 2 ≤ 2 * ε := by
    have h1 : ε * (2 - ε) ≤ 2 * ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg c)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hq.2.1.le (by positivity : 0 ≤ 2 * ε)])
  nlinarith [mul_le_mul_of_nonneg_left hqe (by positivity : 0 ≤ 2 * (n : ℝ))]

/-- Graph nodes O2-ID and O2-C2w (RR-O2 §0, O2-0): derive the
primed logarithmic radius identity from the two actual coordinate multipliers,
at every point with negative v and positive outgoing radius derivatives. -/
theorem o2Id_sourceChartIdentity
    {D : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n nε c ε : ℝ) (hn : 0 < n) (hnε : 0 < nε)
    (hv : p.2 < 0) (hr : 0 < partialV D r p) (hre : 0 < partialV D re p) :
    Real.log (chartVPartial nε (((1 - ε) * c) ^ 2) D re p) -
        Real.log (chartVPartial n (c ^ 2) D r p) =
      Real.log (nε / n) + ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) +
        (Real.log (chartVPartial n (c ^ 2) D re p) -
          Real.log (chartVPartial n (c ^ 2) D r p)) := by
  have hy : 0 < |p.2| := abs_pos.mpr hv.ne
  have hlog (m q d : ℝ) (hm : 0 < m) (hd : 0 < d) :
      Real.log (2 * m * |p.2| ^ q * d) =
        Real.log 2 + Real.log m + q * Real.log |p.2| + Real.log d := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hpow := Real.rpow_pos_of_pos hy q
    rw [Real.log_mul (mul_pos (mul_pos h2 hm) hpow).ne' hd.ne',
      Real.log_mul (mul_pos h2 hm).ne' hpow.ne', Real.log_mul h2.ne' hm.ne',
      Real.log_rpow hy]
  unfold chartVPartial
  rw [hlog nε (((1 - ε) * c) ^ 2) _ hnε hre,
    hlog n (c ^ 2) _ hn hr, hlog n (c ^ 2) _ hn hre,
    Real.log_div hnε.ne' hn.ne', one_div, Real.log_inv]
  ring

/-- Graph node O2-C2w (RR-O2 §7.1, A4w-prime): the source's two
power weights have the displayed minimum when `uStar=min(x,y^(q/(q+2)))`.
This proves the geometric part of the weight conversion in both regimes. -/
theorem o2C2w_minimumWeight (x y q θ : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (hθ : 0 < θ) :
    min (y ^ (-θ)) ((min x (y ^ (q / (q + 2)))) ^ (-θ * (q + 2) / q)) = y ^ (-θ) := by
  have hmin : 0 < min x (y ^ (q / (q + 2))) :=
    lt_min hx (Real.rpow_pos_of_pos hy _)
  have he : -θ * (q + 2) / q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (by linarith)) hq.le
  apply min_eq_left
  have h := Real.rpow_le_rpow_of_nonpos hmin (min_le_right x (y ^ (q / (q + 2)))) he
  have hid : (y ^ (q / (q + 2))) ^ (-θ * (q + 2) / q) = y ^ (-θ) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    field_simp
    <;> ring
  rwa [hid] at h

/-- Graph node O2-C2w (RR64D-CLOSE §2.2): convert the two global
logarithmic bootstrap clauses to the actual common-chart derivative and
reciprocal-lapse bounds, with the exact A4w-prime minimum and A3w loss.
The hypotheses here are the individual source clauses needed for this
conversion, not a claimed export of the full O2-BOOT predecessor. -/
theorem o2C2w_sourcePointwise
    {D : Set (ℝ × ℝ)} {Ω2 r Ω2e re : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 4 ≤ n) (c ε A B H θ : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hu : p.1 < 0) (hv : p.2 < 0) (hvu : |p.2| ≤ |p.1|) (hu1 : |p.1| ≤ 1)
    (hΩ : 0 < Ω2 p) (hΩe : 0 < Ω2e p)
    (hr : 0 < partialV D r p) (hre : 0 < partialV D re p)
    (hBound : ε * (1 + Real.log (1 / |p.2|)) ≤ H)
    (hB3 : |Real.log (Model2.renormLapse D Ω2e re p) -
        Real.log (Model2.renormLapse D Ω2 r p)| ≤ A * ε * (1 + Real.log (1 / |p.1|)))
    (hB4 : |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
          (((1 - ε) * c) ^ 2) D re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
        A * ε * (1 + Real.log (1 / |p.1|)))
    (hC0r : chartVPartial n (c ^ 2) D r p ≤ B * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2)))
    (hC0γ : (Model2.renormLapse D Ω2 r p)⁻¹ ≤ B * (|p.2 / p.1| ^ (c ^ 2) + |p.1| ^ (2 : ℕ))) :
    let K := A + 4 * (n : ℝ) + 2 * c ^ 2
    |chartVPartial n (c ^ 2) D re p - chartVPartial n (c ^ 2) D r p| ≤
        (Real.exp (K * H) * B * K * θ⁻¹) * ε *
          (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2)) *
            min (|p.2| ^ (-θ))
              ((min |p.1| (|p.2| ^ (c ^ 2 / (c ^ 2 + 2)))) ^ (-θ * (c ^ 2 + 2) / c ^ 2)) ∧
    |(Model2.renormLapse D Ω2e re p)⁻¹ - (Model2.renormLapse D Ω2 r p)⁻¹| ≤
        (Real.exp (A * H) * B * A * θ⁻¹) * ε * |p.1| ^ (-θ) *
          (|p.2 / p.1| ^ (c ^ 2) + |p.1| ^ (2 : ℕ)) := by
  intro K
  let ellu := 1 + Real.log (1 / |p.1|)
  let ellv := 1 + Real.log (1 / |p.2|)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hy : 0 < |p.2| := abs_pos.mpr hv.ne
  have hy1 : |p.2| ≤ 1 := hvu.trans hu1
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith [hq.1]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hellv : 1 ≤ ellv := by
    have h := Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy1))
    dsimp [ellv]
    linarith
  have hell : ellu ≤ ellv := by
    have h := Real.log_le_log (one_div_pos.mpr hx) (one_div_le_one_div_of_le hy hvu)
    dsimp [ellu, ellv]
    linarith
  have hlarge : 0 ≤ ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) :=
    o2Id_logLoss_nonneg c ε p.2 hε (by linarith) hy hy1
  have hL : ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) ≤ 2 * c ^ 2 * ε * ellv := by
    have he : ε * (2 - ε) ≤ 2 * ε := by nlinarith
    have hlog : 0 ≤ Real.log (1 / |p.2|) :=
      Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy1))
    have h := mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg c) hlog)
    dsimp [ellv]
    nlinarith only [h, mul_nonneg (sq_nonneg c) hε]
  obtain ⟨hnε, hratio⟩ := o2C2w_logChartRatio n hn c ε hc hε hε1
  have hid := o2Id_sourceChartIdentity n (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
    c ε hn0 hnε hv hr hre
  have hcommon := o2C2w_commonChartLog _ _ _ _ A (4 * n) ε ellu hid hlarge hB4 hratio
  have hm : |Real.log (chartVPartial n (c ^ 2) D re p) -
      Real.log (chartVPartial n (c ^ 2) D r p)| ≤ K * ε * ellv := by
    have he := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ A * ε)
    have h1 := mul_le_mul_of_nonneg_left hellv (by positivity : 0 ≤ 4 * (n : ℝ) * ε)
    dsimp only [K]
    nlinarith only [hcommon, he, h1, hL]
  have hcap : |Real.log (chartVPartial n (c ^ 2) D re p) -
      Real.log (chartVPartial n (c ^ 2) D r p)| ≤ K * H :=
    hm.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound hK)
  have hd : 0 < chartVPartial n (c ^ 2) D r p := by
    unfold chartVPartial
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn0) (Real.rpow_pos_of_pos hy _)) hr
  have hde : 0 < chartVPartial n (c ^ 2) D re p := by
    unfold chartVPartial
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn0) (Real.rpow_pos_of_pos hy _)) hre
  have hrad := o2C2w_radiusDifference _ _ (K * H) hd hde (mul_nonneg hK hH) hcap
  have hγ := div_pos hΩ hr
  have hγe := div_pos hΩe hre
  have hB3cap : |Real.log (Model2.renormLapse D Ω2e re p) -
      Real.log (Model2.renormLapse D Ω2 r p)| ≤ A * H := by
    have he := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ A * ε)
    have hb := mul_le_mul_of_nonneg_left hBound hA
    nlinarith only [hB3, he, hb]
  have hinv := o2C2w_inverseDifference _ _ (A * H) hγ hγe (mul_nonneg hA hH) hB3cap
  have hlogv := o2C2w_logLoss |p.2| θ hy hθ hθ1
  have hlogu := o2C2w_logLoss |p.1| θ hx hθ hθ1
  constructor
  · rw [o2C2w_minimumWeight |p.1| |p.2| (c ^ 2) θ hx hy hq0 hθ]
    calc
      _ ≤ Real.exp (K * H) * chartVPartial n (c ^ 2) D r p *
          |Real.log (chartVPartial n (c ^ 2) D re p) -
            Real.log (chartVPartial n (c ^ 2) D r p)| := hrad
      _ ≤ Real.exp (K * H) * (B * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2))) *
          (K * ε * ellv) := by gcongr
      _ = (Real.exp (K * H) * B * K * ε *
          (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2))) * ellv := by ring
      _ ≤ (Real.exp (K * H) * B * K * ε *
          (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2))) * (θ⁻¹ * |p.2| ^ (-θ)) := by
        gcongr
      _ = _ := by ring
  · calc
      _ ≤ Real.exp (A * H) * (Model2.renormLapse D Ω2 r p)⁻¹ *
          |Real.log (Model2.renormLapse D Ω2e re p) -
            Real.log (Model2.renormLapse D Ω2 r p)| := hinv
      _ ≤ Real.exp (A * H) * (B * (|p.2 / p.1| ^ (c ^ 2) + |p.1| ^ (2 : ℕ))) *
          (A * ε * ellu) := by gcongr
      _ = (Real.exp (A * H) * B * A * ε *
          (|p.2 / p.1| ^ (c ^ 2) + |p.1| ^ (2 : ℕ))) * ellu := by ring
      _ ≤ (Real.exp (A * H) * B * A * ε *
          (|p.2 / p.1| ^ (c ^ 2) + |p.1| ^ (2 : ℕ))) * (θ⁻¹ * |p.1| ^ (-θ)) := by
        gcongr
      _ = _ := by ring

end CriticalCollapse.O2Chain
