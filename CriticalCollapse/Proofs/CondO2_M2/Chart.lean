module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.StripGeometry
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.Cond.O2M2

open Set B0 B0x287 Elem NCData MiscBGB DoubleNull O2Chain

/-- Transfer the two outgoing derivatives through the common power chart
using the full closed strip as the domain of the difference operator. -/
theorem firstStrip_differenceV {n : ℕ} (hn : 4 ≤ n)
    {Λ ε uIn : ℝ} (hΛ : Λ < 0) (he : 0 < ε) (he16 : ε ≤ 1 / 16)
    (hu : uIn < uEps ε) {De : Set (ℝ × ℝ)}
    {Ωe re φe Ω rb φ : ℝ × ℝ → ℝ}
    (heSub : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ De)
    (hSub : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ b0D uIn)
    (heSol : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω (rb ∘ toUV n) φ)
    {p : ℝ × ℝ} (hp : p ∈ RrChainC.firstStrip (b0c n) Λ uIn ε) :
    let c := b0c n
    let d := cEps c ε
    NCData.differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε
        (fun z => re (z.1, b0vOfV n z.2)) rb (toUV n p) =
      chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) De re p -
        chartVPartial n (c ^ 2) (b0D uIn) (rb ∘ toUV n) p := by
  intro c d
  let S := RrChainC.firstStrip c Λ uIn ε
  let SV := EpsChainB.firstStripV n c Λ uIn ε
  have heq : SV = toUV n '' S := rfl
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hneg (z : ℝ × ℝ) (hz : z ∈ S) : z.2 < 0 := (hSub hz).2.2
  have hsu : UniqueDiffOn ℝ S :=
    (RrChainD.rr64b1_restrictAmbientFirstStrip hΛ he hd hu heSol heSub).2.1
  have hchart := background_power_chart 2 hn
  have hid : IsIncrDiffeoOn 2 (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ, ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, by norm_num⟩,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun _ _ => rfl, fun _ _ => rfl,
      contDiffOn_id, contDiffOn_id, fun _ _ _ _ h => h⟩
  let rep : IsNullReparam 2 id id (b0Vchart n) (b0vOfV n) univ univ (Iio 0) (Iio 0) S SV :=
    ⟨hid, hchart, fun z hz => ⟨mem_univ _, hneg z hz⟩, heq⟩
  let J := 2 * (n : ℝ) * |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)
  have hJ := background_inverse_power_jacobian n (b0Vchart_neg (n := n) (hneg p hp))
  have transfer {D : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
      (hinc : S ⊆ D) (hf : ContDiffOn ℝ 1 f D) (hF : ∀ z ∈ S, F (toUV n z) = f z) :
      partialV SV F (toUV n p) = J * partialV D f p := by
    have hDeriv := partials_r_of_reparam (k := 1) rep (by norm_num) hsu
      (hf.mono hinc) hF hp
    have hrestrict := Model2.partialV_subset hinc hsu hp
      (hf.differentiableOn one_ne_zero p (hinc hp))
    simpa only [id_eq, toUV, J, hJ, hrestrict] using hDeriv.2
  have hde := transfer (F := fun z => re (z.1, b0vOfV n z.2))
    heSub (heSol.2.2.2.1.of_le (by norm_num)) (by
      intro z hz
      change re (z.1, b0vOfV n (b0Vchart n z.2)) = re z
      rw [hchart.leftInvOn (hneg z hz), Prod.eta])
  have hd0 := transfer (F := rb) hSub (hSol.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl)
  have hIndex : nEps n ε = RrChainC.firstStripIndex c ε := by
    unfold nEps RrChainC.firstStripIndex cEps
    rw [mul_pow, hc]
  have hjw := background_chart_power_weight hn p.2
  change vEpsFactor n ε (b0Vchart n p.2) *
      partialV SV (fun z => re (z.1, b0vOfV n z.2)) (toUV n p) -
      partialV SV rb (toUV n p) = _
  rw [hde, hd0, ← mul_assoc, firstStrip_own_chart_jacobian hn (hneg p hp), hIndex]
  dsimp only [J, chartVPartial]
  rw [hjw]

/-- Shrinking the cone absorbs the bootstrap coefficient in the absolute A4
bound. The spare power comes from using half the permitted exponent loss
before comparing the two weights. Take `m = 2*n`, `t = |u|`, `y = |V|`. -/
theorem radiusDifference_of_bootstrap {m q η M B N : ℝ}
    (hm : 1 ≤ m) (hη : 0 < η) (hη1 : η ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ U > 0, U ≤ 1 ∧ ∀ {t y ε dv dve : ℝ},
      0 < t → t ≤ U → 0 < y → y ^ m ≤ t → 0 ≤ ε → 0 < dv → 0 < dve →
      ε * (1 + Real.log (1 / t)) ≤ N →
      dv ≤ B * (t ^ (q + 2) + y ^ (m - 1)) →
      |Real.log dve - Real.log dv| ≤ M * ε * (1 + Real.log (1 / t)) →
      |dve - dv| ≤ ε * (y ^ (m - 1 - η) + t ^ (q + 2 - η)) := by
  let θ := η / (2 * m)
  have hθ : 0 < θ := div_pos hη (by linarith)
  have h2θ : 2 * θ ≤ η := by
    have heq : 2 * θ * m = η := by dsimp [θ]; field_simp
    nlinarith only [heq, mul_nonneg hθ.le (sub_nonneg.mpr hm)]
  have hθ1 : θ ≤ 1 := by linarith
  let K := Real.exp (M * N) * B * M * θ⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let U := (1 + K)⁻¹ ^ θ⁻¹
  have hbase : 0 < (1 + K)⁻¹ := inv_pos.mpr (by positivity)
  have hbase1 : (1 + K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨U, Real.rpow_pos_of_pos hbase _, Real.rpow_le_one hbase.le hbase1 (by positivity), ?_⟩
  intro t y ε dv dve ht htU hy hyt hε hdv hdve hcap hbg hlog
  have ht1 : t ≤ 1 := htU.trans (Real.rpow_le_one hbase.le hbase1 (by positivity))
  have hsmall : K * t ^ θ ≤ 1 := by
    have hp := Real.rpow_le_rpow ht.le htU hθ.le
    rw [show U ^ θ = (1 + K)⁻¹ by
      dsimp only [U]
      rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]] at hp
    exact ((mul_le_mul_of_nonneg_left hp hK).trans (by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)))
  have hlogBound : |Real.log dve - Real.log dv| ≤ M * N := by
    exact hlog.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hM)
  have hdiff := o2C2w_radiusDifference dv dve (M * N) hdv hdve (mul_nonneg hM hN) hlogBound
  have hell := o2C2w_logLoss t θ ht hθ hθ1
  have hell0 : 0 ≤ 1 + Real.log (1 / t) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div ht).mpr ht1))
  have hraw : |dve - dv| ≤ K * ε * ((t ^ (q + 2) + y ^ (m - 1)) * t ^ (-θ)) := by
    calc
      _ ≤ Real.exp (M * N) * dv * (M * ε * (1 + Real.log (1 / t))) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ ≤ Real.exp (M * N) * (B * (t ^ (q + 2) + y ^ (m - 1))) *
          (M * ε * (θ⁻¹ * t ^ (-θ))) := by gcongr
      _ = _ := by dsimp only [K]; ring
  have hX : t ^ (q + 2) * t ^ (-θ) ≤ t ^ θ * t ^ (q + 2 - η) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hyθ : t ^ (-(2 * θ)) ≤ y ^ (-η) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy m) hyt (by linarith : -(2 * θ) ≤ 0)
    have heq : m * -(2 * θ) = -η := by dsimp [θ]; field_simp
    rwa [← Real.rpow_mul hy.le, heq] at h
  have hY : y ^ (m - 1) * t ^ (-θ) ≤ t ^ θ * y ^ (m - 1 - η) := by
    have heq : t ^ (-θ) = t ^ θ * t ^ (-(2 * θ)) := by
      rw [← Real.rpow_add ht, show θ + -(2 * θ) = -θ by ring]
    rw [heq, Real.rpow_sub hy (m - 1) η, div_eq_mul_inv, ← Real.rpow_neg hy.le]
    rw [mul_left_comm]
    gcongr
  calc
    _ ≤ K * ε * ((t ^ (q + 2) + y ^ (m - 1)) * t ^ (-θ)) := hraw
    _ ≤ K * ε * (t ^ θ * (y ^ (m - 1 - η) + t ^ (q + 2 - η))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hε)
      rw [add_mul, mul_add, add_comm (t ^ θ * y ^ (m - 1 - η))]
      exact add_le_add hX hY
    _ = (K * t ^ θ) * (ε * (y ^ (m - 1 - η) + t ^ (q + 2 - η))) := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (by positivity)

/-- The two absolute A4 inequalities on the actual closed strip follow
directly from the A4 bootstrap with the cone cutoff chosen after `M4`. -/
theorem firstStrip_a4_of_bootstrap {n : ℕ} (hn : 4 ≤ n) {Λ η M4 B : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1) (hM4 : 0 ≤ M4) (hB : 0 ≤ B) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min (1 / 16) (eps1 uIn)),
      let c := b0c n
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      ∀ {De : Set (ℝ × ℝ)} {Ωe re φe Ω rb φ : ℝ × ℝ → ℝ},
      S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      IsDoubleNullSolution 2 Λ (b0D uIn) Ω (rb ∘ toUV n) φ →
      ∀ p ∈ S,
      let r := rb ∘ toUV n
      let dv := chartVPartial n (c ^ 2) (b0D uIn) r p
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) De re p
      0 < partialV (b0D uIn) r p → 0 < partialV De re p →
      dv ≤ B * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (c ^ 2)) →
      |Real.log dve - Real.log dv| ≤ M4 * ε * (1 + Real.log (1 / |p.1|)) →
      let weight := |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)
      |dve - dv| ≤ ε * weight ∧
      |NCData.differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε
        (fun z => re (z.1, b0vOfV n z.2)) rb (toUV n p)| ≤ ε * weight := by
  let c := b0c n
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ 2 * (n : ℝ) := by linarith
  let N := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨Ua, hUa, _, Ha⟩ := radiusDifference_of_bootstrap (q := c ^ 2) hm hη hη1 hM4 hB hN
  obtain ⟨Ug, hUg, Hg⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let U := min Ua (min Ug (1 / 2))
  refine ⟨U, lt_min hUa (lt_min hUg (by norm_num)), ?_⟩
  intro uIn huIn ε he _ d S De Ωe re φe Ω rb φ hsub hsole hsol p hp r dv dve hrv hrve hbg hboot wt
  have he16 : ε ≤ 1 / 16 := he.2.le.trans (min_le_left _ _)
  have hehalf : ε ≤ 1 / 2 := he16.trans (by norm_num)
  have hUgU : U ≤ Ug := (min_le_right _ _).trans (min_le_left _ _)
  have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUgU).trans huIn.1, huIn.2⟩
  have source (z : ℝ × ℝ) (hz : z ∈ S) : z ∈ O2Chain.firstStrip c Λ uIn ε :=
    ⟨hz.1.1, hz.1.2.1.trans_lt (uEps_neg he.1),
      by simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hz.1.2.2.1,
      by simpa only [Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using hz.2⟩
  have geom (z : ℝ × ℝ) (hz : z ∈ S) := Hg uIn huG ε ⟨he.1, hehalf⟩ z (source z hz)
  obtain ⟨htu, hv, hvu, _⟩ := geom p hp
  have hu : p.1 < 0 := htu.2.trans_lt (uEps_neg he.1)
  have htU : |p.1| ≤ Ua := by
    rw [abs_of_neg hu]
    exact ((neg_le_neg htu.1).trans (neg_le.mp huIn.1)).trans (min_le_left _ _)
  have hvV : 0 < |b0Vchart n p.2| := abs_pos.mpr (b0Vchart_neg hv).ne
  have hVpow : |b0Vchart n p.2| ^ (2 * (n : ℝ)) = |p.2| := by
    change |- |p.2| ^ (1 / (2 * (n : ℝ)))| ^ (2 * (n : ℝ)) = _
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _),
      ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (by positivity : 2 * (n : ℝ) ≠ 0), Real.rpow_one]
  have hcap := o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc he.1 hehalf hv (source p hp).2.2.2
  have hℓ : ε * (1 + Real.log (1 / |p.1|)) ≤ N := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) he.1.le).trans hcap
    exact Real.log_le_log (one_div_pos.mpr (abs_pos.mpr hu.ne))
      (one_div_le_one_div_of_le (abs_pos.mpr hv.ne) hvu)
  have hi : 0 < RrChainC.firstStripIndex c ε :=
    (o2C2w_logChartRatio n hn c ε hc he.1.le (hehalf.trans (by norm_num))).1
  have hpv : 0 < |p.2| := abs_pos.mpr hv.ne
  have hvd : 0 < dv := mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hpv _)) hrv
  have hvde : 0 < dve :=
    mul_pos (mul_pos (mul_pos (by norm_num) hi) (Real.rpow_pos_of_pos hpv _)) hrve
  have hA4 : |dve - dv| ≤ ε * wt :=
    Ha (abs_pos.mpr hu.ne) htU hvV (hVpow ▸ hvu) he.1.le hvd hvde hℓ
      (by rw [background_chart_power_weight hn]; exact hbg) hboot
  have hD : S ⊆ b0D uIn := by
    intro z hz
    obtain ⟨hzU, hzV, hzUV, _⟩ := geom z hz
    exact ⟨hzU.1, by simpa only [abs_of_neg hzV, abs_of_neg (hzU.2.trans_lt (uEps_neg he.1)),
      neg_le_neg_iff] using hzUV, hzV⟩
  have hcone : -1 < uIn := by
    have hUhalf : U ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [huIn.1, hUhalf]
  have hbefore := ((bn01_between_iff huIn.2 hcone he.1).mpr (he.2.trans_le (min_le_right _ _))).1
  exact ⟨hA4, by rwa [firstStrip_differenceV hn hΛ he.1 he16 hbefore hsub hD hsole hsol hp]⟩

end CriticalCollapse.Cond.O2M2
