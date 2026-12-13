module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ChartTransfer
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.MixedPullback
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Geom LocRi191 P66ExtA

/-- Uniformly on a small incoming interval, the perturbed seam lies
on the paper-chart side of the background matching label. -/
theorem exteriorPerturbedSeam_below_background {n : ℕ} (hn : 1 ≤ n) {c Λ : ℝ}
    (hc : 0 < c) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ b ∈ Ico (-U) 0, ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      coordV n (vCurve ((1 - ε) * c) Λ b) < coordV n (vCurve c Λ b) := by
  let q := c ^ 2
  let d := Real.log |Λ| - Real.log 4 / 2
  let U := Real.exp (-(4 * |d| / q ^ 2 + 1))
  have hq : 0 < q := sq_pos_of_pos hc
  refine ⟨U,Real.exp_pos _,?_⟩
  intro b hb ε hε
  let cε := (1 - ε) * c
  let qε := cε ^ 2
  have hcε : 0 < cε := mul_pos (by linarith [hε.2]) hc
  have hcεc : cε < c := by
    dsimp [cε]
    nlinarith only [mul_pos hε.1 hc]
  have hhalf : c / 2 ≤ cε := by
    dsimp [cε]
    nlinarith only [mul_pos (sub_pos.mpr hε.2) hc]
  have hqε : 0 < qε := sq_pos_of_pos hcε
  have hqq : qε < q := pow_lt_pow_left₀ hcεc hcε.le (by decide : (2 : ℕ) ≠ 0)
  have hqLo : q / 4 ≤ qε := by
    have h := pow_le_pow_left₀ (show 0 ≤ c / 2 by positivity) hhalf 2
    dsimp [q,qε]
    nlinarith only [h]
  have hb0 : 0 < |b| := abs_pos.mpr hb.2.ne
  have hbU : |b| ≤ U := by rw [abs_of_neg hb.2]; linarith only [hb.1]
  have hLogb := Real.strictMonoOn_log.monotoneOn hb0 (Real.exp_pos _) hbU
  change Real.log |b| ≤ Real.log U at hLogb
  rw [show Real.log U = -(4 * |d| / q ^ 2 + 1) by simp [U]] at hLogb
  have hProd : q ^ 2 / 4 ≤ qε * q := by
    nlinarith only [mul_le_mul_of_nonneg_right hqLo hq.le]
  have hLower : -(4 * |d| / q ^ 2) ≤ d / (qε * q) := by
    have hInv := div_le_div_of_nonneg_left (abs_nonneg d) (show 0 < q ^ 2 / 4 by positivity) hProd
    have hD := div_le_div_of_nonneg_right (neg_abs_le d) (mul_pos hqε hq).le
    rw [div_div_eq_mul_div] at hInv
    calc
      -(4 * |d| / q ^ 2) ≤ -(|d| / (qε * q)) := by
        apply neg_le_neg
        simpa only [mul_comm |d| 4] using hInv
      _ = -|d| / (qε * q) := by rw [neg_div]
      _ ≤ d / (qε * q) := hD
  have hCoeff (z : ℝ) (hz : 0 < z ^ 2) :
      Real.log (Riid288.curveK z Λ * |b| ^ (z ^ 2 + 2)) =
        -2 * Real.log 4 + d / z ^ 2 + (z ^ 2 + 2) * Real.log |b| := by
    rw [Real.log_mul (Riid288.curveK_pos z hΛ).ne' (Real.rpow_pos_of_pos hb0 _).ne',
      Riid288.curveK,Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _).ne',
      Real.log_rpow (by norm_num),Real.log_rpow (abs_pos.mpr hΛ.ne),Real.log_rpow hb0,zC]
    dsimp [d]
    field_simp [hz.ne']
    ring
  have hStrict :
      Riid288.curveK c Λ * |b| ^ (q + 2) < Riid288.curveK cε Λ * |b| ^ (qε + 2) := by
    apply (Real.strictMonoOn_log.lt_iff_lt
      (mul_pos (Riid288.curveK_pos c hΛ) (Real.rpow_pos_of_pos hb0 _))
      (mul_pos (Riid288.curveK_pos cε hΛ) (Real.rpow_pos_of_pos hb0 _))).mp
    rw [hCoeff c hq,hCoeff cε hqε]
    change -2 * Real.log 4 + d / q + (q + 2) * Real.log |b| <
      -2 * Real.log 4 + d / qε + (qε + 2) * Real.log |b|
    have hDiff : d / qε - d / q = (q - qε) * (d / (qε * q)) := by
      field_simp [hq.ne',hqε.ne']
    have hPos := mul_pos (sub_pos.mpr hqq)
      (show 0 < d / (qε * q) - Real.log |b| by linarith only [hLogb,hLower])
    rw [mul_sub,← hDiff] at hPos
    nlinarith only [hPos]
  have hneg (z : ℝ) (hz : 0 < z ^ 2) : vCurve z Λ b < 0 := by
    rw [Riid288.vCurve_eq hz]
    exact neg_lt_zero.mpr (mul_pos (Riid288.curveK_pos z hΛ) (Real.rpow_pos_of_pos hb0 _))
  exact (b0Vchart_lt_iff hn (hneg cε hqε) (hneg c hq)).mpr (by
    rw [Riid288.vCurve_eq hqε,Riid288.vCurve_eq hq]
    exact neg_lt_neg hStrict)

/-- If the attained mixed chart is the inverse paper chart on the
overlap, it gives the frozen seam label and lapse Jacobian. -/
theorem exteriorMixedChart_seam {n : ℕ} (hn : 1 ≤ n) {L M v V₀ : ℝ}
    (hv : v < 0) (hLM : L < M) (hV : 0 < V₀)
    {K : ℝ → ℝ} {k : ℝ}
    (hK : HasDerivAt K k (coordV n v))
    (hAgree : EqOn K (GammaCe.inverseOutgoingChart n) (Icc L M))
    (hMem : coordV n v ∈ Icc L M) :
    let S := coordV n v
    K S = v ∧ derivWithin K (Icc S V₀) S = 2 * (n : ℝ) * |S| ^ (2 * (n : ℝ) - 1) := by
  intro S
  have hS : S < 0 := SmallB151.coordV_neg hv
  have hK' : HasDerivWithinAt K (GammaCe.outgoingJacobian n S) (Icc L M) S :=
    (GammaCe.inverseOutgoingChart_hasDerivAt n S).hasDerivWithinAt.congr hAgree (hAgree hMem)
  have hJac := (uniqueDiffOn_Icc hLM S hMem).eq_deriv _ hK.hasDerivWithinAt hK'
  refine ⟨?_,?_⟩
  · rw [hAgree hMem,GammaCe.inverseOutgoingChart_eq_b0vOfV,b0vOfV,
      show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl,Real.rpow_natCast]
    exact SmallB151.negPow_coordV hn hv.le
  · rw [hK.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hS.trans hV) S ⟨le_rfl,(hS.trans hV).le⟩),
      hJac,GammaCe.outgoingJacobian_sourceFormula n hS,Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    rfl

/-- The attained mixed development supplies the corrected frozen
rectangle, including the prescribed terminal data and the ordinary
Jacobian in the seam matching equation. -/
theorem exteriorCorrectedRectangle_of_attained
    {n : ℕ} {Λ a b S V₀ c ε vEps : ℝ}
    (hΛ : Λ < 0) (hab : a < b) (hb : b < 0) (hV : 0 < V₀)
    (hS : S ∈ Ioo (b0VGamma n b) 0) (hε : 0 < ε * (2 - ε))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p)
    {K Ki : ℝ → ℝ} (hK : IsIncrDiffeoOn 4 K Ki (Icc S V₀) (Icc (K S) (K V₀)))
    (hbK : b < K S)
    {center : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀))
      centerLine center Ωd rd φd)
    (hDomain : d.domain = kM a b (K V₀))
    {Ω₁ r₁ φ₁ : ℝ × ℝ → ℝ}
    (hSeam : ∀ u ∈ Icc a b, d.radius (u,K S) = r₁ (u,vEps) ∧
      d.scalar (u,K S) = φ₁ (u,vEps) ∧
      d.lapse (u,K S) * derivWithin K (Icc S V₀) S =
        2 * (n : ℝ) * |S| ^ (2 * (n : ℝ) - 1) * Ω₁ (u,vEps)) :
    let T := tildeVMap (b0P n a V₀) c b ε Ω r
    let J := Icc (T S) (T V₀)
    let V := Function.invFunOn T (Icc S V₀)
    let χ := K ∘ V
    let ΩT := outgoingChartLapse J χ d.lapse
    let rT := outgoingChartField χ d.radius
    let φT := outgoingChartField χ d.scalar
    (∀ w ∈ J,
      (rT (b,w), Real.log (ΩT (b,w)), φT (b,w)) =
        (r (b,V w), -ε * c ^ 2 * (2 - ε) * Real.log |b| + Real.log (Ω (b,V w)),
          (1 - ε) * φ (b,V w))) →
    let S₂ := (fun p : ℝ × ℝ => (p.1,T p.2)) '' (Icc a b ×ˢ Icc S 0)
    let E := Icc a b ×ˢ Icc 0 (T V₀)
    let PT := S₂ ∪ E
    IsDoubleNullSolution 3 Λ PT ΩT rT φT ∧
    (∀ p ∈ PT, 0 < rT p ∧ 0 < partialV PT rT p) ∧
    (∀ u ∈ Icc a b, rT (u,T S) = r₁ (u,vEps) ∧ φT (u,T S) = φ₁ (u,vEps) ∧
      ΩT (u,T S) * deriv T S = 2 * (n : ℝ) * |S| ^ (2 * (n : ℝ) - 1) * Ω₁ (u,vEps)) ∧
    ∀ v ∈ Icc S V₀, rT (b,T v) = r (b,v) ∧ φT (b,T v) = (1 - ε) * φ (b,v) ∧
      ΩT (b,T v) = |b| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω (b,v) := by
  intro T J V χ ΩT rT φT hTerminal S₂ E PT
  have hbI : b ∈ Ico a 0 := ⟨hab.le,hb⟩
  have hSV := hS.2.trans hV
  obtain ⟨_,_,_,hT,hPT⟩ := exteriorTildeVMap_domain hbI hS.2 hV hS.1.le hBg hSlope
  change IsIncrDiffeoOn 4 T V (Icc S V₀) J at hT
  change PT = kR a b (T S) (T V₀) at hPT
  have hMap : MapsTo (fun v : ℝ => (b,v)) (Icc S V₀) (b0P n a V₀) :=
    fun _ hv => ⟨hab.le,hb,hS.1.le.trans hv.1,hv.2⟩
  have hR : DifferentiableOn ℝ (fun v => r (b,v)) (Icc S V₀) :=
    (hBg.2.2.2.1.differentiableOn (by norm_num)).comp (by fun_prop) hMap
  have hRV (v : ℝ) (hv : v ∈ Icc S V₀) :
      0 < derivWithin (fun z => r (b,z)) (Icc S V₀) v := by
    have hd := (hBg.2.2.2.1.differentiableOn (by norm_num) (b,v) (hMap hv)).hasFDerivWithinAt
    have hDv := hd.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v (Icc S V₀) b).prodMk (hasDerivWithinAt_id v (Icc S V₀))) hMap
    change 0 < derivWithin (r ∘ Prod.mk b) (Icc S V₀) v
    rw [hDv.derivWithin (uniqueDiffOn_Icc hSV v hv)]
    exact hSlope (b,v) (hMap hv)
  let G := fun v => d.lapse (b,K v) * derivWithin K (Icc S V₀) v
  have hData (v : ℝ) (hv : v ∈ Icc S V₀) :
      d.lapse (b,K v) * derivWithin K (Icc S V₀) v = G v ∧
      d.radius (b,K v) = r (b,v) ∧ d.scalar (b,K v) = (1 - ε) * φ (b,v) := by
    have he := hTerminal (T v) (hT.mapsTo hv)
    simp only [rT,φT,outgoingChartField,χ,Function.comp_apply,hT.leftInvOn hv] at he
    exact ⟨rfl,congrArg Prod.fst he,congrArg (fun p => p.2.2) he⟩
  obtain ⟨hSol,hPos,hSeam',_⟩ :=
    exteriorFullRectangle_of_mixed hΛ hab hSV hT hK hbK d hDomain hData hR hRV
  have hSS : S ∈ Icc S V₀ := ⟨le_rfl,hSV.le⟩
  obtain ⟨dS,_,hD⟩ := exteriorTildeVMap_hasDerivAt (c := c) hbI hV
    ⟨hS.1,hSV⟩ hε hBg (hSlope _ (hMap hSS))
  have hDT : derivWithin T (Icc S V₀) S = deriv T S :=
    (hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hSV S hSS)).trans hD.deriv.symm
  rw [hPT]
  refine ⟨hSol,hPos,?_,?_⟩
  · intro u hu
    obtain ⟨hr',hφ',hΩ'⟩ := hSeam' u hu
    obtain ⟨hr,hφ,hΩ⟩ := hSeam u hu
    rw [hDT] at hΩ'
    exact ⟨hr'.trans hr,hφ'.trans hφ,hΩ'.trans hΩ⟩
  · intro v hv
    have hTv := hT.mapsTo hv
    have he := hTerminal (T v) hTv
    rw [hT.leftInvOn hv] at he
    have hΩlog := congrArg (fun p => p.2.1) he
    have hDataPos : 0 < Ω (b,v) := hBg.2.2.2.2.2.1 _ (hMap hv)
    have hPertPos : 0 < ΩT (b,T v) := hSol.2.2.2.2.2.1 _ ⟨⟨hab.le,le_rfl⟩,hTv⟩
    have hExp := congrArg Real.exp hΩlog
    change Real.exp (Real.log (ΩT (b,T v))) = Real.exp
      (-ε * c ^ 2 * (2 - ε) * Real.log |b| + Real.log (Ω (b,v))) at hExp
    rw [Real.exp_log hPertPos,Real.exp_add,Real.exp_log hDataPos,
      mul_comm (-ε * c ^ 2 * (2 - ε)), ← Real.rpow_def_of_pos (abs_pos.mpr hb.ne)] at hExp
    exact ⟨congrArg Prod.fst he,congrArg (fun p => p.2.2) he,by simpa only [neg_mul] using hExp⟩

end CriticalCollapse.Cond
