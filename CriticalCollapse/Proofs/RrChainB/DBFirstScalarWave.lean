module

public import CriticalCollapse.Proofs.Prio7.DifferenceFirstForcing
public import CriticalCollapse.Proofs.Prio7.DifferenceFirstWave
public import CriticalCollapse.Proofs.RrChainB.FromFullC

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- RR-63-DB §1.4: the normalized logarithmic gamma remainder gives
the pointwise lapse product used in the weighted wave. -/
theorem rr63Db_weightedWaveLapse {g ge O rv R eps K G W X s : ℝ}
    (hg : 0 < g) (hge : 0 < ge) (hX : 1 ≤ X) (hs : 0 ≤ s)
    (hG : 1 ≤ G) (_hW : 0 ≤ W) (hK : 0 ≤ K)
    (he : eps ∈ Icc (0:ℝ) 1) (hgv : g ≤ G*X^s)
    (hl : |Real.log ge-(eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log g)| ≤ K*eps)
    (hO : O = ge*rv) (hrv : rv ≤ 1) (hsmall : R^2*X^s ≤ W) :
    R^2*O ≤ Real.exp K*2*G*W := by
  let M := G*X^s
  have hM : 1 ≤ M := by
    have hp : 1 ≤ X^s := Real.one_le_rpow hX hs
    dsimp only [M]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hp), hG, hp]
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hLM := Real.log_nonneg hM
  have hscale : (1-eps)^2 ≤ 1 := by
    nlinarith only [mul_nonneg he.1 (show 0 ≤ 2-eps by linarith only [he.2])]
  have hfac : eps*(2-eps) ≤ 1 := by nlinarith only [sq_nonneg (eps-1)]
  have hlog : Real.log ge ≤ K+Real.log 2+Real.log M := by
    have hp := mul_le_mul_of_nonneg_left (Real.log_le_log hg hgv) (sq_nonneg (1-eps))
    have hm := mul_le_mul_of_nonneg_right hscale hLM
    have hn := mul_le_mul_of_nonneg_right hfac (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have hk := mul_le_mul_of_nonneg_left he.2 hK
    nlinarith only [(le_abs_self _).trans hl,hp,hm,hn,hk]
  have hge' := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hge, Real.exp_add, Real.exp_add, Real.exp_log hMp,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at hge'
  calc
    R^2*O ≤ R^2*ge := by
      rw [hO]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hge.le hrv) (sq_nonneg R)
    _ ≤ R^2*(Real.exp K*2*M) := mul_le_mul_of_nonneg_left hge' (sq_nonneg R)
    _ = Real.exp K*2*G*(R^2*X^s) := by dsimp [M]; ring
    _ ≤ _ := by gcongr

/-- RR-63-DB §1.4: the uncommuted C radius bounds and D0 on the same
solution imply the two integrable terms of the weighted scalar wave. -/
theorem rr63Db_firstScalarWaveFromBounds {D : Set (ℝ × ℝ)}
    {O r phi OE R phiE : ℝ × ℝ → ℝ} {L eps K B E M d δ : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE R phiE)
    (heps : 0 ≤ eps) (hK : 0 ≤ K) (hB : 0 ≤ B) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hd : 1/2 ≤ d) {p : ℝ × ℝ} (hp : p ∈ D) (huv : p.1 ≤ p.2) (hv : p.2 < 0)
    (hr : 0 < r p) (hrU : r p ≤ |p.1|) (hrR : r p ≤ 3*R p)
    (hR : 0 < R p)
    (hru : |partialU D R p| ≤ 1) (hrv : |partialV D R p| ≤ 1)
    (hlapse : (R p)^2*OE p ≤ M)
    (hD0 : |scalarDifference phi phiE eps p| ≤ E*eps*r p*|p.1|^δ)
    (hDr : |radiusDifference r R p| ≤ K*eps*(r p)^2*|p.1|)
    (hDu : |partialU D (radiusDifference r R) p| ≤ K*eps*r p*|p.1|)
    (hDv : |partialV D (radiusDifference r R) p| ≤ K*eps*(r p)^2*|p.1/p.2|^d)
    (hφU : |partialU D (fun q => (1-eps)*phi q) p| ≤ B/|p.1|)
    (hφV : |partialV D (fun q => (1-eps)*phi q) p| ≤ B/|p.2| *|p.1/p.2|^(-1/2:ℝ))
    (hφUV : |partialU D (partialV D (fun q => (1-eps)*phi q)) p| ≤
        B/(r p)/|p.2| *|p.1/p.2|^(-1/2:ℝ)) :
    |partialU D (partialV D (fun q => Real.sqrt (R q)*scalarDifference phi phiE eps q)) p| ≤
      (6*K*B*eps)*Real.sqrt (R p)*|p.1/p.2|^d+
        (3*E*(|L| *M+1)/4*eps)*|p.1|^δ/Real.sqrt (R p) := by
  have hu := abs_pos.mpr (huv.trans_lt hv).ne
  have hv0 := abs_pos.mpr hv.ne
  have hVle : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hv,abs_of_neg (huv.trans_lt hv)]
    exact neg_le_neg huv
  rw [abs_div] at hDv hφV hφUV
  have hF := Prio7.rr63Db_firstForcingMajorant hr hu hv0 hVle hrU hd heps hB hK
    hDr hDu hDv hφU hφV hφUV
  change |scalarDifferenceForcing D r R phi eps p| ≤ _ at hF
  rw [← abs_div] at hF
  have hF' : |scalarDifferenceForcing D r R phi eps p| ≤
      (12*K*B)*eps*R p*|p.1/p.2|^d := by
    apply hF.trans
    calc
      _ ≤ 4*K*B*eps*(3*R p)*|p.1/p.2|^d := by gcongr
      _ = _ := by ring
  have hf : |scalarDifference phi phiE eps p| ≤ (3*E)*eps*R p*|p.1|^δ := by
    apply hD0.trans
    calc
      _ ≤ E*eps*(3*R p)*|p.1|^δ := by gcongr
      _ = _ := by ring
  convert Prio7.rr63Db_weightedFirstWaveBound hs he hp hR heps
    (show 0 ≤ 12*K*B by positivity) (show 0 ≤ 3*E by positivity) hM hF' hf hlapse hru hrv
    using 1
  ring

end CriticalCollapse.RrChainB
