module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
public import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.StripGeometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveSize
public import CriticalCollapse.Proofs.Rrx294.Parameters
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData MiscBGB DoubleNull O2Chain

/-- Transfer the two outgoing derivatives through the common power chart
using the full closed strip as the domain of the difference operator. -/
private theorem firstStrip_commonRadiusDifference {n : ℕ} (hn : 4 ≤ n)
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

/-- Absorb an incoming logarithm into the outgoing weight when the latter
coordinate to the power m is at most the incoming coordinate. -/
private theorem firstStrip_logPowerTransfer {x y m η k : ℝ}
    (_hx : 0 < x) (hy : 0 < y) (hm : 1 ≤ m) (hmx : y^m ≤ x)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    (1 + Real.log (1/x))*y^k ≤ (m/η)*y^(k-η) := by
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hy m) hmx
  rw [Real.log_rpow hy] at hlog
  have hell : 1 + Real.log (1/x) ≤ m * (1 + Real.log (1/y)) := by
    simp only [one_div,Real.log_inv]
    linarith
  have h := mul_le_mul_of_nonneg_right (hell.trans (mul_le_mul_of_nonneg_left
    (o2C2w_logLoss y η hy hη hη1) (by linarith))) (Real.rpow_nonneg hy.le k)
  calc
    _ ≤ (m*(η⁻¹*y^(-η)))*y^k := h
    _ = _ := by rw [Real.rpow_sub hy,Real.rpow_neg hy.le]; ring

private theorem firstStrip_logSumTransfer {x y m η k l : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hm : 1 ≤ m) (hmx : y^m ≤ x)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    (1 + Real.log (1/x))*(y^k + x^l) ≤ (m/η)*(y^(k-η) + x^(l-η)) := by
  have h₁ := firstStrip_logPowerTransfer (k := k) hx hy hm hmx hη hη1
  have h₂ := firstStrip_logPowerTransfer (k := l) hx hx le_rfl (le_of_eq (Real.rpow_one x)) hη hη1
  have hcoef := div_le_div_of_nonneg_right hm hη.le
  rw [mul_add,mul_add]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx.le _)))

/-- Proposition 6.4 (L.2579, 2605). On the actual strip the logarithmic
slope bound gives the A4 row in its closed common-chart derivative domain. -/
theorem firstStrip_a4FromLog {n : ℕ} (hn : 4 ≤ n) {Λ η M B : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (hB : 0 < B) :
    let c := b0c n
    ∃ C > 0, ∀ {uIn ε : ℝ}, uIn < uEps ε → ε ∈ Ioc (0:ℝ) (1/16) →
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let DB := b0D uIn
      ∀ {De : Set (ℝ × ℝ)} {Ωe re φe Ω rb φ : ℝ × ℝ → ℝ},
      S ⊆ De → S ⊆ DB → IsDoubleNullSolution 2 Λ De Ωe re φe →
      IsDoubleNullSolution 2 Λ DB Ω (rb ∘ toUV n) φ →
      ∀ p ∈ S,
        let dv := chartVPartial n (c^2) DB (rb ∘ toUV n) p
        let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re p
        0 < partialV DB (rb ∘ toUV n) p → 0 < partialV De re p →
        dv ≤ B*(|p.1|^(c^2+2)+|p.2|^(c^2)) →
        |Real.log dve - Real.log dv| ≤ M*ε*(1+Real.log (1/|p.1|)) →
        |differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε
          (fun z => re (z.1,b0vOfV n z.2)) rb (toUV n p)| ≤
          C*ε*(|b0Vchart n p.2|^(2*(n:ℝ)-1-η) + |p.1|^(c^2+2-η)) := by
  intro c
  let m := 2*(n:ℝ)
  let N := 1 + Real.log 2
  have hN : 0 < N := add_pos one_pos (Real.log_pos (by norm_num))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ m := by dsimp only [m]; linarith
  let C := Real.exp (M*N)*B*M*(m/η)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro uIn ε hu he d S DB De Ωe re φe Ω rb φ hDe hDB hse hs p hp dv dve hv hve hb hlog
  let x := |p.1|
  let y := |b0Vchart n p.2|
  have hpD := hDB hp
  have hx : 0 < x := abs_pos.mpr (hpD.2.1.trans_lt hpD.2.2).ne
  have hy : 0 < y := abs_pos.mpr (b0Vchart_neg hpD.2.2).ne
  have hvp : 0 < |p.2| := abs_pos.mpr hpD.2.2.ne
  have hxy : y^m ≤ x := by
    change |- |p.2|^(1/(2*(n:ℝ)))|^(2*(n:ℝ)) ≤ _
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos hvp _),← Real.rpow_mul hvp.le,
      one_div_mul_cancel (by positivity : 2*(n:ℝ) ≠ 0),Real.rpow_one,abs_of_neg hpD.2.2]
    change -p.2 ≤ |p.1|
    rw [abs_of_neg (hpD.2.1.trans_lt hpD.2.2)]
    exact neg_le_neg hpD.2.1
  have hi := (o2C2w_logChartRatio n hn c ε (b0Par_c_sq n hn) he.1.le (he.2.trans (by norm_num))).1
  have hdv : 0 < dv := mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hvp _)) hv
  have hdve : 0 < dve := mul_pos (mul_pos (mul_pos two_pos hi) (Real.rpow_pos_of_pos hvp _)) hve
  have hepos := he.1
  have hcap := firstStrip_epsilon_log_scale he.1 (he.2.trans (by norm_num)) hp.1.2.1
  have habs := o2C2w_radiusDifference dv dve (M*N) hdv hdve (mul_nonneg hM.le hN.le)
    (hlog.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hM.le))
  have hW := firstStrip_logSumTransfer (k := m-1) (l := c^2+2) hx hy hm hxy hη hη1
  have hb' : dv ≤ B*(y^(m-1)+x^(c^2+2)) := by
    dsimp only [y,m,x]
    rw [background_chart_power_weight hn,add_comm]
    exact hb
  rw [firstStrip_commonRadiusDifference hn hΛ he.1 he.2 hu hDe hDB hse hs hp]
  calc
    |dve-dv| ≤ Real.exp (M*N)*dv*|Real.log dve - Real.log dv| := habs
    _ ≤ Real.exp (M*N)*(B*(y^(m-1)+x^(c^2+2)))*(M*ε*(1+Real.log (1/x))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le) hlog (abs_nonneg _)
        (by positivity)
    _ = (Real.exp (M*N)*B*M*ε)*((1+Real.log (1/x))*(y^(m-1)+x^(c^2+2))) := by ring
    _ ≤ (Real.exp (M*N)*B*M*ε)*((m/η)*(y^(m-1-η)+x^(c^2+2-η))) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by dsimp only [C,y,m,x]; ring

/-- The perturbed matching curve controls the ratio v/u on the whole strip. -/
private theorem firstStrip_ratioGeometry {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc (0:ℝ) (1/16),
      ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
        0 < |p.1| ∧ |p.1| ≤ 1 ∧ 0 < |p.2/p.1| ∧ |p.2/p.1| ≤ 1 ∧ |p.2/p.1|^2 ≤ |p.1| := by
  intro c
  obtain ⟨K,hK,HK⟩ := epsilon_curve_coefficient_uniform hn (b0Par_c_sq n hn) hΛ
  have hK0 : 0 < K := one_pos.trans_le hK
  let U := min 1 (1/K^2)
  refine ⟨U,lt_min one_pos (by positivity),?_⟩
  intro uIn hu ε he p hp
  have hd : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [he.2]) (b0Par_c_pos n hn).ne'
  have hv := hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hd (uEps_neg he.1))
  have hpu := hp.1.2.1.trans_lt (uEps_neg he.1)
  let x := |p.1|
  let y := |p.2/p.1|
  have hx : 0 < x := abs_pos.mpr hpu.ne
  have hy : 0 < y := abs_pos.mpr (div_ne_zero hv.ne hpu.ne)
  have hxu : x ≤ U := by dsimp only [x]; rw [abs_of_neg hpu]; linarith only [hu.1,hp.1.1]
  have hx1 := hxu.trans (min_le_left _ _)
  have hKx := (le_div_iff₀ (sq_pos_of_pos hK0)).mp (hxu.trans (min_le_right _ _))
  have hcv := hp.1.2.2.1
  rw [epsilon_curve_monomial hd] at hcv
  have hvbound : |p.2| ≤ K*x^2 := by
    rw [abs_of_neg hv]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (2:ℝ) ≤ (cEps c ε)^2+2 by nlinarith [sq_nonneg (cEps c ε)])
    rw [Real.rpow_two] at hpow
    exact (neg_le_of_neg_le hcv).trans (mul_le_mul (HK ε he.1.le he.2).2 hpow (Real.rpow_nonneg hx.le _) hK0.le)
  have hybound : y ≤ K*x := by
    dsimp only [y]; rw [abs_div]
    apply (div_le_iff₀ hx).mpr
    simpa only [sq,mul_assoc] using hvbound
  have hsq : y^2 ≤ x := calc
    _ ≤ (K*x)^2 := pow_le_pow_left₀ hy.le hybound _
    _ = (x*K^2)*x := by ring
    _ ≤ 1*x := mul_le_mul_of_nonneg_right hKx hx.le
    _ = x := one_mul _
  exact ⟨hx,hx1,hy,by nlinarith only [hsq,hx1,sq_nonneg (y-1)],hsq⟩

/-- Proposition 6.4 (L.2578, 2584–2598). Convert the weak logarithmic
lapse comparison into the printed reciprocal comparison using the lower
perturbed lapse estimate on the attained development. -/
theorem firstStrip_a3FromLog {n : ℕ} (hn : 4 ≤ n) {Λ η M B : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (hB : 0 < B) :
    let c := b0c n
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 E,
      let d := cEps c ε
      ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, ∀ γ γε : ℝ, 0 < γ → 0 < γε →
        B⁻¹ * (|p.2|^(d^2) * |p.1|^(-d^2) + |p.1|^2)⁻¹ ≤ γε →
        |Real.log (γε/γ)| ≤ M*ε*(1+Real.log (1/|p.1|)) →
        |γε⁻¹ - γ⁻¹| ≤ C*ε*(|p.2/p.1|^(c^2-η) + |p.1|^(2-η)) := by
  intro c
  obtain ⟨U,hU,HU⟩ := firstStrip_ratioGeometry hn hΛ
  let N := 1 + Real.log 2
  let t := η/2
  have hN : 0 < N := add_pos one_pos (Real.log_pos (by norm_num))
  have ht : 0 < t := half_pos hη
  let C := Real.exp (M*N)*B*M*(2/t)
  refine ⟨C,by dsimp only [C]; positivity,U,hU,min (1/16) (η/4),lt_min (by norm_num) (by positivity),?_⟩
  intro uIn hu ε he d p hp γ γε hγ hγε hlo hlog
  have h16 := he.2.trans (min_le_left _ _)
  have heη := he.2.trans (min_le_right _ _)
  have hepos := he.1
  obtain ⟨hx,hx1,hy,hy1,hrel⟩ := HU uIn hu ε ⟨he.1,h16⟩ p hp
  let x := |p.1|
  let y := |p.2/p.1|
  let W := y^(d^2)+x^(2:ℝ)
  have hW : 0 < W := add_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)
  have hweight : |p.2|^(d^2) * |p.1|^(-d^2) + |p.1|^2 = W := by
    dsimp only [W,y,x]
    rw [abs_div,Real.div_rpow (abs_nonneg _) (abs_nonneg _),Real.rpow_neg (abs_nonneg _),div_eq_mul_inv,Real.rpow_two]
  rw [hweight,← mul_inv_rev] at hlo
  have hgi : γε⁻¹ ≤ B*W := by
    have h := (inv_anti₀ (inv_pos.mpr (mul_pos hW hB)) hlo)
    simpa only [inv_inv,mul_comm W B] using h
  have hcap := firstStrip_epsilon_log_scale hepos (h16.trans (by norm_num)) hp.1.2.1
  rw [Real.log_div hγε.ne' hγ.ne',abs_sub_comm] at hlog
  have hdiff := o2C2w_inverseDifference γε γ (M*N) hγε hγ (mul_nonneg hM.le hN.le)
    (hlog.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hM.le))
  have hgap := o2J2_positiveGap n hn c (b0Par_c_sq n hn)
  have hshift := (Rrx294.rrP_parameterShifts hgap.1 hgap.2.1 hepos.le h16).2.2.1
  have hpow := firstStrip_logSumTransfer (k := d^2) (l := 2) hx hy (by norm_num : (1:ℝ) ≤ 2)
    (by simpa only [Real.rpow_two] using hrel) ht (by dsimp only [t]; linarith)
  have hycmp : y^(d^2-t) ≤ y^(c^2-η) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by dsimp only [d,t]; linarith only [hshift,heη])
  have hxcmp : x^((2:ℝ)-t) ≤ x^(2-η) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by dsimp only [t]; linarith)
  rw [abs_sub_comm]
  calc
    _ ≤ Real.exp (M*N)*γε⁻¹*|Real.log γ - Real.log γε| := hdiff
    _ ≤ Real.exp (M*N)*(B*W)*(M*ε*(1+Real.log (1/x))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgi (Real.exp_pos _).le) hlog (abs_nonneg _) (by positivity)
    _ = (Real.exp (M*N)*B*M*ε)*((1+Real.log (1/x))*W) := by ring
    _ ≤ (Real.exp (M*N)*B*M*ε)*((2/t)*(y^(c^2-η)+x^(2-η))) :=
      mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left (add_le_add hycmp hxcmp) (by positivity))) (by positivity)
    _ = _ := by dsimp only [C,x,y]; ring

end CriticalCollapse.Cond
