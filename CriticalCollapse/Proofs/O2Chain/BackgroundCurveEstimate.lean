module

public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.MiscBGB.StripCorner
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set Elem Ri211 MiscBGB NCData

private theorem matching_gap {q : ℝ} (hq : 7 / 8 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ 2 - q * (q + 1) ∧ 2 - q * (q + 1) ≤ (q + 1) / 2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ q + 2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q + 1 by linarith)]

/-- Graph node O2-BG-CE (BG-CEPS steps 2–4): normalizing the scalar by
the geometric mean of the two coordinates gives the relative Raychaudhuri
bound without estimating a difference of two unbounded quotients. -/
theorem o2BgCe_normalizedRaychaudhuri {x y r d f c δ A : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 1 / 4 ≤ d)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A)
    (hr : |r / x - 1 / 2| ≤ A * δ) (hv : |d - 1 / 2| ≤ A * δ)
    (hf : |Real.sqrt x * Real.sqrt y * f - c| ≤ A * δ) :
    |r * f ^ 2 / d - c ^ 2 / y| ≤
      (8 * A * (|c| + A) ^ 2 + 4 * A * (2 * |c| + A)) * δ / y := by
  let z := Real.sqrt x * Real.sqrt y * f
  have hz : |z - c| ≤ A * δ := hf
  have hAδ : A * δ ≤ A := by nlinarith
  have hzabs : |z| ≤ |c| + A := by
    calc
      |z| = |z - c + c| := by rw [sub_add_cancel]
      _ ≤ |z - c| + |c| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hsq : |z ^ 2 - c ^ 2| ≤ A * δ * (2 * |c| + A) := by
    rw [show z ^ 2 - c ^ 2 = (z - c) * (z + c) by ring, abs_mul]
    exact mul_le_mul hz ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have hrd : |r / x - d| ≤ 2 * A * δ := by
    rw [show r / x - d = (r / x - 1 / 2) - (d - 1 / 2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hzsq : z ^ 2 = x * y * f ^ 2 := by
    dsimp only [z]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hd0 : 0 < d := by linarith
  have hid : r * f ^ 2 / d - c ^ 2 / y =
      (((r / x - d) * z ^ 2) / d + (z ^ 2 - c ^ 2)) / y := by
    rw [hzsq]
    field_simp
    <;> ring
  rw [hid, abs_div, abs_of_pos hy]
  apply div_le_div_of_nonneg_right _ hy.le
  apply (abs_add_le _ _).trans
  have hfirst : |(r / x - d) * z ^ 2 / d| ≤ 8 * A * δ * (|c| + A) ^ 2 := by
    rw [abs_div, abs_mul, (abs_of_nonneg (sq_nonneg z) : |z ^ 2| = z ^ 2), abs_of_pos hd0]
    apply (div_le_iff₀ hd0).mpr
    have hprod := mul_le_mul hrd (sq_le_sq' (by linarith [neg_abs_le z]) (le_abs_self z |>.trans hzabs))
      (sq_nonneg z) (by positivity : 0 ≤ 2 * A * δ)
    calc
      _ ≤ (2 * A * δ) * (|c| + A) ^ 2 := hprod
      _ = (8 * A * δ * (|c| + A) ^ 2) * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  nlinarith only [hfirst, hsq, show 0 ≤ A * δ * (2 * |c| + A) by positivity]

private theorem background_regionI_matching_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
      ∀ uIn < 0, |uIn| ≤ U →
      let c := b0c n
      let q := c ^ 2
      let R := regionK q ((4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / q)) uIn
      let D := B0.b0D uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      let g := Model2.renormLapse D Ω r
      ∀ p ∈ R,
        1 / 4 ≤ partialV D r p ∧ partialV D r p ≤ 3 / 4 ∧
        |partialV D r p - 1 / 2| ≤ A * |p.1| ^ (2 - q * (q + 1)) ∧
        |r p - (p.2 - p.1) / 2| ≤ A * |p.1| ^ (3 : ℕ) ∧
        |partialV D φ p - GarfExact.phiV c p| ≤
          A * (|p.1| ^ (2 : ℕ) * (|p.1| ^ (q - 1 / 2) * |p.2| ^ (-q - 1 / 2))) ∧
        A⁻¹ * (|p.1| / |p.2|) ^ q ≤ g p ∧ g p ≤ A * (|p.1| / |p.2|) ^ q := by
  obtain ⟨_, _, A, hA, U, hU, hU1, hUS, _, _, _, _, HU⟩ := u9Bg hn hΛ
  refine ⟨A, hA, U, hU, hU1, hUS, ?_⟩
  intro uIn huIn hinU c q R D Ω r φ hsol hdata g p hp
  have hRD := bgSource_regionI_subset hn hΛ uIn
  have hpD : p ∈ D := hRD hp
  have hK : 0 < (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨O, rx, φx, HS, _, _⟩ :=
    HU 0 uIn (by norm_num) (by norm_num) huIn hinU c (Or.inl rfl)
  have hdiff := (HS.1 2 le_rfl).2.1
  have hsolR := Model2.isDoubleNullSolution_mono hsol hRD hdiff
  have hdataR := RiiOwnerB.centerData_restrict hsol hdiff hRD hdata
  obtain ⟨hO, hr, hφ⟩ := HS.2.2.2.2.2.1 Ω r φ hsolR hdataR
  have hd : partialV R rx p = partialV D r p := by
    rw [Calc.partialV_congr hr hp]
    exact Model2.partialV_subset hRD hdiff hp
      (hsol.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hf : partialV R φx p = partialV D φ p := by
    rw [Calc.partialV_congr hφ hp]
    exact Model2.partialV_subset hRD hdiff hp
      (hsol.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hγ : O p / partialV R rx p = g p := by
    change O p / partialV R rx p = Ω p / partialV D r p
    rw [hO hp, hd]
  have hbase := HS.2.2.2.2.2.2.1 p hp
  have hsign := (HS.2.2.2.2.2.2.2.2.1.1 p hp).1
  have hscalar := (HS.2.2.2.2.2.2.2.2.1.1 p hp).2.2.2.2.2.1
  have hr0 : 0 ≤ rx p := (by linarith only [hp.2.2.1] : 0 ≤ (p.2 - p.1) / 4).trans
    hsign.2.2.2.2.1
  have hr1 : rx p ≤ |p.1| := by
    rw [abs_of_neg hp.2.1]
    linarith only [hsign.2.2.2.2.2.1, hpD.2.2, hp.2.1]
  have hrad := hbase.2.2.2.2.2.2.2.2.2.1
  have hG0 := Rij276.regionK_subset_D0 hK hp
  have hG := (GarfExact.garfExact_first c hG0).2.2.2.1
  have hGs := (GarfExact.garfExact_smooth c).2.differentiableOn (by simp)
  have hGV : partialV R (GarfExact.phi c) p = GarfExact.phiV c p :=
    (Model2.partialV_subset (Rij276.regionK_subset_D0 hK) hdiff hp (hGs p hG0)).trans hG
  rw [DoubleNull.partialV_sub (hdiff p hp)
    ((HS.1 2 le_rfl).2.2.2.2.1.differentiableOn (by norm_num) p hp)
    ((hGs p hG0).mono (Rij276.regionK_subset_D0 hK)), hf, hGV] at hscalar
  have hPower := hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  change A⁻¹ * (|p.1| / |p.2|) ^ q ≤ O p / partialV R rx p ∧
    O p / partialV R rx p ≤ A * (|p.1| / |p.2|) ^ q at hPower
  rw [hγ] at hPower
  refine ⟨hd ▸ hsign.1, hd ▸ hsign.2.1, hd ▸ hbase.2.2.2.2.2.2.2.1, ?_, ?_, hPower⟩
  · rw [← hr hp]
    apply hrad.trans
    calc
      _ ≤ A * (rx p ^ 2 * |p.1|) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ ≤ _ := by
        have hsq : rx p ^ 2 ≤ |p.1| ^ 2 := pow_le_pow_left₀ hr0 hr1 2
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (abs_nonneg p.1)) hA.le
        simpa only [pow_succ, pow_one, mul_assoc] using hmul
  · rw [mul_assoc] at hscalar
    exact hscalar.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr1 2) (by positivity)) hA.le)

/-- Graph node O2-BG-CE (RR-O2 §3): estimates on the actual matching
curve for every physical background with the prescribed centre data.
U9-BG gives the estimates on the enlarged Region I and identifies
the restriction of each such background by uniqueness. -/
theorem o2BgCe_source {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {Ustar uStar UB0 UC2 εP4 εRR : ℝ}
    (hUstar : 0 < Ustar) (huStar : 0 < uStar) (hUB0 : 0 < UB0)
    (hUC2 : 0 < UC2) (hεP4 : 0 < εP4) (hεRR : 0 < εRR) :
    let c := b0c n
    let q := c ^ 2
    let uBG := min (min Ustar uStar)
      (min UB0 (min ((Riid288.curveK c Λ / 4) ^ (-(1 / (q + 1)) : ℝ)) UC2))
    let εBG := min εRR (min εP4 (1 / 20 : ℝ))
    ∃ C > 0, ∀ η ∈ Ioc 0 ((2 - q * (q + 1)) / 40),
      let _θ := η / (40 * (n : ℝ))
      ∃ uO2 > 0, ∃ εO2 > 0, uO2 ≤ uBG ∧
      ∀ uIn ∈ Ico (-uO2) 0,
      ∀ ε ∈ Ioo 0 (min (min εO2 (Elem.eps1 uIn)) εBG),
      let D := B0.b0D uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ S1' : Set (ℝ × ℝ), S1' ⊆ firstStrip c Λ uIn ε →
      (∀ p ∈ S1', ∀ z ∈ firstStrip c Λ uIn ε, z.1 ≤ p.1 → z.2 ≤ p.2 → z ∈ S1') →
      (∀ u ∈ Icc uIn (Elem.uEps ε),
        (u, vCurve ((1 - ε) * c) Λ u) ∈ S1') →
      ∀ u ∈ Icc uIn (Elem.uEps ε),
        let v := vCurve ((1 - ε) * c) Λ u
        let p := (u, v)
        let γ := Model2.renormLapse D Ω r
        |partialV D (fun z => Real.log (γ z)) p - q / (|v|)| ≤
          C * |u| ^ (2 - q * (q + 1)) / |v| ∧
        (C⁻¹ * |u| ^ (-(q * (((1 - ε) * c) ^ 2 + 1))) ≤ γ p ∧
          γ p ≤ C * |u| ^ (-(q * (((1 - ε) * c) ^ 2 + 1)))) ∧
        partialV D r p ∈ Icc (1 / 4) 1 ∧
        |r p - |u| / 2| ≤ C * (|u| ^ (3 : ℕ) + |u| ^ (q + 2)) := by
  let c := b0c n
  let q := c ^ 2
  let gap := 2 - q * (q + 1)
  let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / q)
  let uBG := min (min Ustar uStar)
    (min UB0 (min ((Riid288.curveK c Λ / 4) ^ (-(1 / (q + 1)) : ℝ)) UC2))
  have hc := b0Par_c_sq n hn
  have hq : q ∈ Ico (7 / 8) 1 := (b0Par_c_sq_mem n hn).1
  have hgap : 0 ≤ gap ∧ gap ≤ (q + 1) / 2 := matching_gap hq.1 hq.2.le
  have hq1 : q ≤ 1 := hq.2.le
  have hq0 : 0 ≤ q := sq_nonneg c
  have huBG : 0 < uBG := lt_min (lt_min hUstar huStar) (lt_min hUB0
    (lt_min (Real.rpow_pos_of_pos (by have := Riid288.curveK_pos c hΛ; positivity) _) hUC2))
  obtain ⟨A, hA, U, hU, hU1, hUS, HU⟩ := background_regionI_matching_inputs hn hΛ
  obtain ⟨UI, hUI, _, EI, hEI, hEI16, HI⟩ := bgStrip_curve_inclusion hn hc hΛ
  obtain ⟨lo, hlo, hi, hhi, HW⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let L := Real.exp (-5 * (Real.log 4 + |Real.log (|Λ|)|))
  let H := Real.exp (5 * (Real.log 4 + |Real.log (|Λ|)|))
  have hL : 0 < L := Real.exp_pos _
  have hH : 0 < H := Real.exp_pos _
  let B := A + hi + A * lo ^ (-q) + |c| * Real.sqrt hi
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := 1 + B + (8 * B * (|c| + B) ^ 2 + 4 * B * (2 * |c| + B)) +
    A * L ^ (-q) + A * H ^ q
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCB : B ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ 8 * B * (|c| + B) ^ 2 + 4 * B * (2 * |c| + B) by positivity,
      show 0 ≤ A * L ^ (-q) + A * H ^ q by positivity]
  have hCQ : 8 * B * (|c| + B) ^ 2 + 4 * B * (2 * |c| + B) ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ A * L ^ (-q) + A * H ^ q by positivity]
  refine ⟨C, hC, ?_⟩
  intro η hη θ
  let εO2 := min EI (min εP4 εRR)
  refine ⟨min uBG (min U UI), lt_min huBG (lt_min hU hUI), εO2,
    lt_min hEI (lt_min hεP4 hεRR), min_le_left _ _, ?_⟩
  intro uIn huIn ε hε D Ω r φ hsol hdata S1' hsub hpast hmatch u hu v p γ
  have heO2 : ε ≤ εO2 := (hε.2.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
  have heI : ε ≤ EI := heO2.trans (min_le_left _ _)
  have he16 := heI.trans hEI16
  have hu0 := hu.2.trans_lt (Elem.uEps_neg hε.1)
  have hin : |uIn| ≤ min uBG (min U UI) := by
    rw [abs_of_neg huIn.2]
    exact neg_le.mp huIn.1
  have hinU := hin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hinI := hin.trans ((min_le_right _ _).trans (min_le_right _ _))
  let R := regionK q K uIn
  have hce : 0 < ((1 - ε) * c) ^ 2 := sq_pos_of_ne_zero
    (mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne')
  have hce0 : cEps c ε ≠ 0 := fun h => by
    change (1 - ε) * c = 0 at h
    rw [h] at hce
    norm_num at hce
  have hve : vCurveEps c Λ ε u = v := by
    change vCurveEps c Λ ε u = vCurve (cEps c ε) Λ u
    rw [epsilon_curve_monomial hce0, background_curve_monomial hce0]
    rfl
  have hp : p ∈ R := by
    have hh := HI ε uIn u hε.1 heI hinI hu
    rw [hve] at hh
    exact hh
  have hRD := bgSource_regionI_subset hn hΛ uIn
  have hpD : p ∈ D := hRD hp
  have hv0 : v < 0 := hpD.2.2
  let x := |u|
  let y := |v|
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hy : 0 < y := abs_pos.mpr hv0.ne
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [abs_of_neg hu0]
    rw [abs_of_neg huIn.2] at hinU
    linarith only [hu.1, hinU, hU1]
  obtain ⟨hylo, hyhi⟩ := HW ε ⟨hε.1, he16.trans (by norm_num)⟩ u hu0 hu.2 hx1
  change lo * x ^ (q + 2) ≤ y at hylo
  change y ≤ hi * x ^ (q + 2) at hyhi
  obtain ⟨hdlo, hdhi, hdErr, hrad', hscalar, hPower⟩ :=
    HU uIn huIn.2 hinU Ω r φ hsol hdata p hp
  have hradErr : |r p - x / 2| ≤ A * x ^ 3 + hi * x ^ (q + 2) / 2 := by
    have hid : r p - x / 2 = (r p - (v - u) / 2) + v / 2 := by
      dsimp only [x]
      rw [abs_of_neg hu0]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hrad', hyhi]
  have hradNorm : |r p / x - 1 / 2| ≤ B * x ^ gap := by
    rw [show r p / x - 1 / 2 = (r p - x / 2) / x by field_simp [hx.ne'], abs_div, abs_of_pos hx]
    apply (div_le_iff₀ hx).mpr
    have hp3 : x ^ (3 : ℕ) ≤ x ^ gap * x := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_one hx.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
        norm_num
        linarith only [hgap.2, hq1])
    have hpq : x ^ (q + 2) ≤ x ^ gap * x := by
      rw [← Real.rpow_add_one hx.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hgap.2, hq.1])
    have hAB : A + hi / 2 ≤ B := by dsimp only [B]; linarith [show 0 ≤ A * lo ^ (-q) + |c| * Real.sqrt hi by positivity]
    exact hradErr.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hp3 hA.le,
        mul_le_mul_of_nonneg_left hpq hhi.le,
        mul_le_mul_of_nonneg_right hAB (show 0 ≤ x ^ gap * x by positivity)])
  have hderiv : |partialV D r p - 1 / 2| ≤ B * x ^ gap := by
    exact hdErr.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [B]; linarith [show 0 ≤ A * lo ^ (-q) + |c| * Real.sqrt hi by positivity])
      (by positivity))
  let f := partialV D φ p
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hy
  have haeq : GarfExact.a p = a := by
    change Real.sqrt (-u) = Real.sqrt |u|
    rw [abs_of_neg hu0]
  have hbeq : GarfExact.b p = b := by
    change Real.sqrt (-v) = Real.sqrt |v|
    rw [abs_of_neg hv0]
  have hsGrow : |a * b * (f - GarfExact.phiV c p)| ≤ A * lo ^ (-q) * x ^ gap := by
    rw [abs_mul, abs_of_pos (mul_pos ha hb)]
    apply (mul_le_mul_of_nonneg_left hscalar (mul_pos ha hb).le).trans
    have hmono := Real.rpow_le_rpow_of_nonpos
      (mul_pos hlo (Real.rpow_pos_of_pos hx _)) hylo (neg_nonpos.mpr hq0)
    rw [Real.mul_rpow hlo.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le] at hmono
    calc
      a * b * (A * (x ^ 2 * (x ^ (q - 1 / 2) * y ^ (-q - 1 / 2)))) = A * (x ^ (q + 2) * y ^ (-q)) := by
        dsimp only [a, b]
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_two]
        calc
          _ = A * ((x ^ (1 / 2 : ℝ) * x ^ (2 : ℝ) * x ^ (q - 1 / 2)) *
              (y ^ (1 / 2 : ℝ) * y ^ (-q - 1 / 2))) := by ring
          _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hy]; ring_nf
      _ ≤ A * (x ^ (q + 2) * (lo ^ (-q) * x ^ ((q + 2) * -q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) hA.le
      _ = _ := by
        rw [show A * (x ^ (q + 2) * (lo ^ (-q) * x ^ ((q + 2) * -q))) =
          A * lo ^ (-q) * (x ^ (q + 2) * x ^ ((q + 2) * -q)) by ring, ← Real.rpow_add hx]
        congr 2
        dsimp only [gap]
        ring
  have hgarfError : |a * b * GarfExact.phiV c p - c| ≤ |c| * Real.sqrt hi * x ^ gap := by
    rw [GarfExact.phiV, haeq, hbeq]
    have hid : a * b * (c / (b * (a + b))) - c = -(c * (b / (a + b))) := by
      field_simp [hb.ne', (add_pos ha hb).ne'] <;> ring
    rw [hid, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / (a + b))]
    have hw := Real.sqrt_le_sqrt hyhi
    rw [Real.sqrt_mul hhi.le, Real.sqrt_eq_rpow (x ^ (q + 2)), ← Real.rpow_mul hx.le] at hw
    calc
      _ ≤ |c| * (b / a) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hb.le ha (by linarith)) (abs_nonneg _)
      _ ≤ |c| * (Real.sqrt hi * x ^ ((q + 2) * (1 / 2)) / a) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw ha.le) (abs_nonneg _)
      _ = |c| * (Real.sqrt hi * x ^ ((q + 1) / 2)) := by
        dsimp only [a]
        rw [Real.sqrt_eq_rpow x, mul_div_assoc, ← Real.rpow_sub hx]
        ring_nf
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hgap.2)
            (Real.sqrt_nonneg hi)) (abs_nonneg c)
  have hfNorm : |a * b * f - c| ≤ B * x ^ gap := by
    rw [show a * b * f - c =
      a * b * (f - GarfExact.phiV c p) + (a * b * GarfExact.phiV c p - c) by ring]
    apply (abs_add_le _ _).trans
    dsimp only [B]
    nlinarith only [hsGrow, hgarfError, show 0 ≤ (A + hi) * x ^ gap by positivity]
  have hlog := Ident.pDvLogGamma_fst hsol hpD (show partialV D r p ≠ 0 by linarith)
  have hRay := o2BgCe_normalizedRaychaudhuri hx hy hdlo (Real.rpow_nonneg hx.le _)
    (Real.rpow_le_one hx.le hx1 hgap.1) hB hradNorm hderiv hfNorm
  change A⁻¹ * (x / y) ^ q ≤ γ p ∧ γ p ≤ A * (x / y) ^ q at hPower
  let ke := Riid288.curveK ((1 - ε) * c) Λ
  have hke : 0 < ke := Riid288.curveK_pos _ hΛ
  have logKe := o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le (he16.trans (by norm_num))
  change |Real.log ke| ≤ _ at logKe
  have hkeL : L ≤ ke := by
    rw [← Real.exp_log hke]
    apply Real.exp_le_exp.mpr
    linarith only [logKe, neg_le_abs (Real.log ke)]
  have hkeH : ke ≤ H := by
    rw [← Real.exp_log hke]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans logKe
  have hyEq : y = ke * x ^ (((1 - ε) * c) ^ 2 + 2) := by
    dsimp only [y, v, ke, x]
    rw [Riid288.vCurve_eq hce, abs_neg, abs_of_pos (mul_pos hke (Real.rpow_pos_of_pos hx _))]
  have hpowEq : (x / y) ^ q = ke ^ (-q) * x ^ (-(q * (((1 - ε) * c) ^ 2 + 1))) := by
    rw [hyEq, Real.div_rpow hx.le (by positivity), Real.mul_rpow hke.le (by positivity),
      ← Real.rpow_mul hx.le, Real.rpow_neg hke.le]
    calc
      _ = (ke ^ q)⁻¹ * (x ^ q / x ^ ((((1 - ε) * c) ^ 2 + 2) * q)) := by ring
      _ = _ := by
        rw [← Real.rpow_sub hx]
        congr 2
        ring
  rw [hpowEq] at hPower
  refine ⟨?_, ⟨?_, ?_⟩, ⟨hdlo, hdhi.trans (by norm_num)⟩, ?_⟩
  · change |partialV D (fun z => Real.log
      (Model2.renormLapse D Ω r z)) p - q / y| ≤ _
    rw [hlog]
    exact hRay.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCQ (by positivity)) hy.le)
  · have hcoef : C⁻¹ ≤ A⁻¹ * ke ^ (-q) := by
      have hC' : A * H ^ q ≤ C := by
        dsimp only [C]
        linarith [show 0 ≤ B + (8 * B * (|c| + B) ^ 2 + 4 * B * (2 * |c| + B)) + A * L ^ (-q) by positivity]
      rw [Real.rpow_neg hke.le, ← mul_inv]
      apply inv_anti₀ (by positivity)
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hke.le hkeH (sq_nonneg c)) hA.le).trans hC'
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans
      (by simpa only [mul_assoc] using hPower.1)
  · have hcoef : A * ke ^ (-q) ≤ C := by
      have hh := Real.rpow_le_rpow_of_nonpos hL hkeL (neg_nonpos.mpr hq0)
      exact (mul_le_mul_of_nonneg_left hh hA.le).trans (by
        dsimp only [C]
        linarith [show 0 ≤ B + (8 * B * (|c| + B) ^ 2 + 4 * B * (2 * |c| + B)) + A * H ^ q by positivity])
    exact hPower.2.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity))
  · apply hradErr.trans
    have hA' : A ≤ C := (show A ≤ B by dsimp only [B]; linarith [show 0 ≤ A * lo ^ (-q) + |c| * Real.sqrt hi by positivity]).trans hCB
    have hhi' : hi / 2 ≤ C := (show hi / 2 ≤ B by dsimp only [B]; linarith [show 0 ≤ A * lo ^ (-q) + |c| * Real.sqrt hi by positivity]).trans hCB
    dsimp only [x]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hA' (by positivity))
      (calc
        hi * |u| ^ (q + 2) / 2 = (hi / 2) * |u| ^ (q + 2) := by ring
        _ ≤ C * |u| ^ (q + 2) := mul_le_mul_of_nonneg_right hhi' (by positivity))

end CriticalCollapse.O2Chain
