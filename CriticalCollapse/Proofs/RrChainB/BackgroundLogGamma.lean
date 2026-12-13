module

public import CriticalCollapse.Proofs.RiEps.GammaRadialCalculus
public import CriticalCollapse.Proofs.RrChainB.GammaSecond

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.524–525): the
background second logarithmic gamma jet has weight V inverse squared.
The additional r S term in the scalar second jet is retained and
absorbed using the source smallness r squared S. -/
theorem rr63Dc2E2_backgroundLogMajorant
    {r U V X H S B CS p a b j : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (hV : 0 < V) (hX : 0 < X)
    (hU : U = V*X) (hH : 0 ≤ H) (hH1 : H ≤ 1) (hH2 : X*H^2 = 1)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hCS : 0 ≤ CS) (hsmall : r^2*S ≤ CS)
    (hp : 1/4 ≤ p)
    (ha : |a| ≤ B/V*H) (hb : |b| ≤ B*(V⁻¹^2*H+r/V*S))
    (hj : |j| ≤ B*r*X*S) :
    |r*a^2/p| ≤ 4*B^2/V ∧
    |a^2+2*r*a*b/p-r*a^2*j/p^2| ≤ (9*B^2+8*B^2*CS+16*B^3*CS)/V^2 := by
  have hUp : 0 < U := by rw [hU]; positivity
  have hp0 : 0 < p := by linarith only [hp]
  have hi : p⁻¹ ≤ 4 := by
    rw [← one_div]
    apply (div_le_iff₀ hp0).mpr
    linarith only [hp]
  have hi0 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hi2 : (p^2)⁻¹ ≤ (4 : ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hi0 hi 2
  have hHsq : H^2 = V/U := by
    apply (eq_div_iff hUp.ne').mpr
    rw [hU]
    linear_combination V*hH2
  have hHsq1 : H^2 ≤ 1 := by nlinarith only [hH,hH1]
  have hquot : r/U ≤ 1 := (div_le_one hUp).mpr hrU
  have h0 : |r*a^2/p| ≤ 4*B^2/V := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hp0]
    calc
      _ = r* |a|^2*p⁻¹ := by ring
      _ ≤ r*(B/V*H)^2*4 := by gcongr
      _ = (4*B^2/V)*(r/U) := by rw [mul_pow,hHsq]; field_simp
      _ ≤ (4*B^2/V)*1 := by gcongr
      _ = _ := mul_one _
  have h1 : |a^2| ≤ B^2/V^2 := by
    rw [abs_pow]
    calc
      _ ≤ (B/V*H)^2 := by gcongr
      _ = (B^2/V^2)*H^2 := by ring
      _ ≤ (B^2/V^2)*1 := by gcongr
      _ = _ := mul_one _
  have h2 : |2*r*a*b/p| ≤ 8*B^2*(1+CS)/V^2 := by
    simp only [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos hp0,
      show |(2 : ℝ)| = 2 by norm_num]
    calc
      _ = 2*r* |a| * |b| *p⁻¹ := by ring
      _ ≤ 2*r*(B/V*H)*(B*(V⁻¹^2*H+r/V*S))*4 := by gcongr
      _ = (8*B^2/V^2)*(r/V*H^2+r^2*S*H) := by ring
      _ = (8*B^2/V^2)*(r/U+r^2*S*H) := by rw [hHsq]; field_simp
      _ ≤ (8*B^2/V^2)*(1+CS*1) := by gcongr
      _ = _ := by ring
  have h3 : |r*a^2*j/p^2| ≤ 16*B^3*CS/V^2 := by
    simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hr,abs_of_pos hp0]
    calc
      _ = r* |a|^2* |j| *(p^2)⁻¹ := by ring
      _ ≤ r*(B/V*H)^2*(B*r*X*S)*(4 : ℝ)^2 := by gcongr
      _ = (16*B^3/V^2)*(r^2*S)*(X*H^2) := by ring
      _ = (16*B^3/V^2)*(r^2*S) := by rw [hH2,mul_one]
      _ ≤ (16*B^3/V^2)*CS := by gcongr
      _ = _ := by ring
  refine ⟨h0,?_⟩
  calc
    _ ≤ |a^2|+|2*r*a*b/p|+|r*a^2*j/p^2| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ B^2/V^2+8*B^2*(1+CS)/V^2+16*B^3*CS/V^2 := by gcongr
    _ = _ := by ring

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4): differentiate the
actual background log-gamma transport equation and derive both log
jet bounds from primitive radius/scalar majorants. No background
second-log estimate or lapse derivative estimate is assumed. -/
theorem rr63Dc2E2_backgroundLogOnDomain
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hpos : ∀ q ∈ D, 0 < partialV D r q)
    {z : ℝ × ℝ} (hz : z ∈ D)
    {U V X H S B CS : ℝ}
    (hr : 0 ≤ r z) (hrU : r z ≤ U) (hV : 0 < V) (hX : 0 < X)
    (hU : U = V*X) (hH : 0 ≤ H) (hH1 : H ≤ 1) (hH2 : X*H^2 = 1)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hCS : 0 ≤ CS) (hsmall : (r z)^2*S ≤ CS)
    (hp : 1/4 ≤ partialV D r z)
    (ha : |partialV D phi z| ≤ B/V*H)
    (hb : |partialV D (partialV D phi) z| ≤ B*(V⁻¹^2*H+r z/V*S))
    (hj : |partialV D (partialV D r) z| ≤ B*r z*X*S) :
    let g := fun q => O q/partialV D r q
    |partialV D (fun q => Real.log (g q)) z| ≤ 4*B^2/V ∧
    |partialV D (partialV D (fun q => Real.log (g q))) z| ≤
      (9*B^2+8*B^2*CS+16*B^3*CS)/V^2 := by
  intro g
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 phi D := hs.2.2.2.2.1.of_le (by norm_num)
  have hfirst : EqOn (partialV D (fun q => Real.log (g q)))
      (fun q => r q*(partialV D phi q)^2/partialV D r q) D := by
    intro q hq
    exact Ident.pDvLogGamma_fst hs hq (hpos q hq).ne'
  have hsecond := RiEps.gammaCoefficient_partialV (hs.2.1 z hz)
    (hr2.differentiableOn (by norm_num) z hz)
    (differentiableWithinAt_partialV hf2 hs.2.1 hz)
    (differentiableWithinAt_partialV hr2 hs.2.1 hz) (hpos z hz).ne'
  have hid : partialV D (partialV D (fun q => Real.log (g q))) z =
      (partialV D phi z)^2+
      2*r z*partialV D phi z*partialV D (partialV D phi) z/partialV D r z-
      r z*(partialV D phi z)^2*partialV D (partialV D r) z/(partialV D r z)^2 := by
    rw [partialV_congr hfirst hz,hsecond]
    field_simp
  obtain ⟨H1,H2⟩ := rr63Dc2E2_backgroundLogMajorant hr hrU hV hX hU hH hH1 hH2
    hS hB hCS hsmall hp ha hb hj
  exact ⟨by rw [hfirst hz]; exact H1,by rw [hid]; exact H2⟩

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.523–525):
the gamma jets used by the exponential conversion follow from gamma's
size and its two log jets. The second identity retains the squared
first log jet, and all derivatives are within the same source domain. -/
theorem rr63Dc2E2_gammaJetsOfLog
    {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hg : ∀ q ∈ D, 0 < g q) {p : ℝ × ℝ} (hp : p ∈ D)
    {BG BL S V : ℝ} (hBG : 0 ≤ BG) (hS : 0 ≤ S)
    (hsize : |g p| ≤ BG*S)
    (hl1 : |partialV D (fun q => Real.log (g q)) p| ≤ BL/V)
    (hl2 : |partialV D (partialV D (fun q => Real.log (g q))) p| ≤ BL/V^2) :
    |partialV D g p| ≤ BG*BL*S/V ∧
    |partialV D (partialV D g) p| ≤ BG*(BL+BL^2)*S/V^2 := by
  let L := fun q => Real.log (g q)
  have hL : ContDiffOn ℝ 2 L D := hG.log (fun q hq => (hg q hq).ne')
  have hfirst : EqOn (partialV D g) (fun q => g q*partialV D L q) D := by
    intro q hq
    change partialV D g q = g q*partialV D (fun t => Real.log (g t)) q
    rw [GT03.partialV_log (hD q hq) (hG.differentiableOn (by norm_num) q hq)
      (hg q hq).ne']
    field_simp [(hg q hq).ne']
  have hsecond : partialV D (partialV D g) p =
      g p*(partialV D (partialV D L) p+(partialV D L p)^2) := by
    rw [partialV_congr hfirst hp,
      partialV_mul (hD p hp) (hG.differentiableOn (by norm_num) p hp)
        (differentiableWithinAt_partialV hL hD hp),hfirst hp]
    ring
  constructor
  · rw [hfirst hp,abs_mul]
    calc
      _ ≤ (BG*S)*(BL/V) := by gcongr
      _ = _ := by ring
  · rw [hsecond,abs_mul]
    calc
      _ ≤ (BG*S)*(|partialV D (partialV D L) p|+|partialV D L p|^2) := by
        gcongr
        calc
          _ ≤ |partialV D (partialV D L) p|+|(partialV D L p)^2| := abs_add_le _ _
          _ = _ := by rw [abs_pow]
      _ ≤ (BG*S)*(BL/V^2+(BL/V)^2) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RrChainB
