module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.GarfR.Bounds
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (BG-CEPS §7.1): the Region I radius and
scalar error powers are bounded relative to the Garfinkle scalar
scale, using the physical Region I width. -/
theorem o2D2_thetaRegionIProducts {q K s z r : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : 0 < K)
    (hz : 0 < z) (hzs : z ≤ s) (hs1 : s ≤ 1)
    (hwidth : K * s ^ (q + 2) ≤ z) (hr : r ≤ s) :
    let T := s ^ (-(1 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ))
    r * s ^ q * z ^ (-q - 1) ≤ K ^ (-q) * T ∧
      z * (r * (s / z) ^ (q + 1)) ≤ K ^ (-q) := by
  intro T
  have hs := hz.trans_le hzs
  have hKq : 0 < K ^ (-q) := Real.rpow_pos_of_pos hK _
  have hratio : (s / z) ^ q ≤ K ^ (-q) * s ^ (-(q * (q + 1))) := by
    have hdiv : s / z ≤ s / (K * s ^ (q + 2)) :=
      div_le_div_of_nonneg_left hs.le (by positivity) hwidth
    calc
      (s / z) ^ q ≤ (s / (K * s ^ (q + 2))) ^ q :=
        Real.rpow_le_rpow (by positivity) hdiv hq
      _ = K ^ (-q) * s ^ (-(q * (q + 1))) := by
        rw [Real.div_rpow hs.le (by positivity), Real.mul_rpow hK.le (by positivity),
          ← Real.rpow_mul hs.le, Real.rpow_neg hK.le]
        rw [show s ^ q / (K ^ q * s ^ ((q + 2) * q)) =
          (K ^ q)⁻¹ * (s ^ q / s ^ ((q + 2) * q)) by ring]
        rw [← Real.rpow_sub hs, show q - (q + 2) * q = -(q * (q + 1)) by ring]
  have hnorm : s ^ 2 * (s / z) ^ q ≤ K ^ (-q) := by
    calc
      s ^ 2 * (s / z) ^ q ≤ s ^ 2 * (K ^ (-q) * s ^ (-(q * (q + 1)))) :=
        mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ = K ^ (-q) * s ^ (2 - q * (q + 1)) := by
        rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hs]
        simp only [Nat.cast_ofNat, sub_eq_add_neg]
      _ ≤ K ^ (-q) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hKq.le
        apply Real.rpow_le_one hs.le hs1
        nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq1), hq1]
      _ = _ := mul_one _
  have hroot : (z / s) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hs).mpr hzs) (by norm_num)
  have hsplit : s * s ^ q * z ^ (-q - 1) =
      T * ((s ^ 2 * (s / z) ^ q) * (z / s) ^ (1 / 2 : ℝ)) := by
    dsimp only [T]
    rw [Real.div_rpow hs.le hz.le, Real.div_rpow hz.le hs.le, ← Real.rpow_natCast]
    calc
      _ = s ^ (q + 1) * z ^ (-q - 1) := by
        conv_lhs => enter [1, 1]; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs, add_comm (1 : ℝ) q]
      _ = s ^ (-(1 / 2 : ℝ) + 2 + q - 1 / 2) *
          z ^ (-(3 / 2 : ℝ) - q + 1 / 2) := by
        congr 1 <;> congr 1 <;> ring_nf
      _ = _ := by
        rw [Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_add hs,
          Real.rpow_add hz, Real.rpow_sub hz]
        ring
  constructor
  · calc
      r * s ^ q * z ^ (-q - 1) ≤ s * s ^ q * z ^ (-q - 1) := by gcongr
      _ = T * ((s ^ 2 * (s / z) ^ q) * (z / s) ^ (1 / 2 : ℝ)) := hsplit
      _ ≤ T * (K ^ (-q) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp only [T]; positivity)
        exact mul_le_mul hnorm hroot (by positivity) hKq.le
      _ = K ^ (-q) * T := by ring
  · calc
      z * (r * (s / z) ^ (q + 1)) ≤ z * (s * (s / z) ^ (q + 1)) := by gcongr
      _ = s ^ 2 * (s / z) ^ q := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        field_simp
      _ ≤ K ^ (-q) := hnorm

/-- Graph node O2-D2 (BG-CEPS §7.1): the Region I null jet
bounds give the Garfinkle scale for the second Bondi quotient. -/
theorem o2D2_thetaRegionIQuotient {q K A s z r d f f₂ d₂ : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : 0 < K) (hA : 0 ≤ A)
    (hz : 0 < z) (hzs : z ≤ s) (hs1 : s ≤ 1)
    (hwidth : K * s ^ (q + 2) ≤ z) (hr : r ≤ s)
    (hd : 1 / 4 ≤ d)
    (hf : |f| ≤ A * (s * z) ^ (-(1 / 2 : ℝ)))
    (hf₂ : |f₂| ≤ s ^ (-(1 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ)) +
      A * (r * s ^ q * z ^ (-q - 1)))
    (hd₂ : |d₂| ≤ A * (r * (s / z) ^ (q + 1))) :
    |f₂ / d ^ 2 - f * d₂ / d ^ 3| ≤
      (16 * (1 + A * K ^ (-q)) + 64 * A ^ 2 * K ^ (-q)) *
        (s ^ (-(1 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ))) := by
  have hs := hz.trans_le hzs
  have hd0 : 0 < d := by linarith only [hd]
  let T := s ^ (-(1 / 2 : ℝ)) * z ^ (-(3 / 2 : ℝ))
  obtain ⟨hscalar, hradius⟩ := o2D2_thetaRegionIProducts hq hq1 hK hz hzs hs1 hwidth hr
  change r * s ^ q * z ^ (-q - 1) ≤ K ^ (-q) * T at hscalar
  have hfT : (s * z) ^ (-(1 / 2 : ℝ)) = T * z := by
    dsimp only [T]
    rw [Real.mul_rpow hs.le hz.le, mul_assoc]
    congr 1
    conv_rhs => enter [2]; rw [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    norm_num
  rw [hfT] at hf
  have hfirst : |f₂| ≤ T * (1 + A * K ^ (-q)) := by
    calc
      _ ≤ T + A * (K ^ (-q) * T) :=
        hf₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left hscalar hA) T)
      _ = _ := by ring
  have hsecond : |f * d₂| ≤ T * (A ^ 2 * K ^ (-q)) := by
    rw [abs_mul]
    calc
      _ ≤ (A * (T * z)) * (A * (r * (s / z) ^ (q + 1))) :=
        mul_le_mul hf hd₂ (abs_nonneg _) (by dsimp only [T]; positivity)
      _ = (T * A ^ 2) * (z * (r * (s / z) ^ (q + 1))) := by ring
      _ ≤ (T * A ^ 2) * K ^ (-q) := mul_le_mul_of_nonneg_left hradius (by
        dsimp only [T]
        positivity)
      _ = _ := mul_assoc _ _ _
  have hi : d⁻¹ ≤ 4 := by
    have hh := inv_le_inv₀ hd0 (by norm_num : 0 < (1 / 4 : ℝ))
    simpa using hh.mpr hd
  calc
    _ ≤ |f₂ / d ^ 2| + |f * d₂ / d ^ 3| := abs_sub _ _
    _ = |f₂| * d⁻¹ ^ 2 + |f * d₂| * d⁻¹ ^ 3 := by
      rw [abs_div, abs_div, abs_of_pos (pow_pos hd0 _), abs_of_pos (pow_pos hd0 _),
        div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]
    _ ≤ (T * (1 + A * K ^ (-q))) * 4 ^ 2 + (T * (A ^ 2 * K ^ (-q))) * 4 ^ 3 := by
      gcongr
    _ = _ := by ring

open Set Elem Ri211 MiscBGB

/-- Graph node O2-D2 (BG-CEPS §7.1): the selected physical background
has the Region I second Bondi bound in its original centre-normalized
chart, by the landed U9-BG and Garfinkle estimates. -/
theorem o2D2_thetaBackgroundRegionI_raw {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0,
        let c := b0c n
        let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c ^ 2)
        let D := regionK (c ^ 2) K uIn
        let r := bgSourceRadius hn hΛ uIn
        let φ := bgSourceScalar hn hΛ uIn
        ∀ p ∈ D, |bondiRadial D r (bondiRadial D r φ) p| ≤
          C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨_, _, A, hA, U, hU, hU1, hUS, _, _, _, _, H⟩ := u9Bg hn hΛ
  let c := b0c n
  let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let C := 16 * (1 + A * K ^ (-(c ^ 2))) + 64 * A ^ 2 * K ^ (-(c ^ 2))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨U, hU, hU1, hUS, C, hC, ?_⟩
  intro uIn huIn c' K' D r φ p hp
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  obtain ⟨Oe, re, φe, HS, _, HID⟩ :=
    H 0 uIn (by norm_num) (by norm_num) huIn.2 hcut c (Or.inl rfl)
  obtain ⟨_, hr, hφ, _⟩ := HID rfl
  have hsol := HS.1 2 le_rfl
  have hL0 := (HS.2.2.2.2.2.2.2.2.1.1 p hp).1
  have hscalar := HS.2.2.2.2.2.2.2.2.1.2.1 p hp
  have hscalar2 := HS.2.2.2.2.2.2.2.2.1.2.2.1 p hp
  have hz0 : p.2 < 0 := (bgSource_regionI_subset hn hΛ uIn hp).2.2
  have hz : 0 < |p.2| := abs_pos.mpr hz0.ne
  have hzs : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp.2.1, abs_of_neg hz0]
    linarith only [hp.2.2.1]
  have hs1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith only [hp.1, huIn.1, hU1]
  have hwidth : K * |p.1| ^ (c ^ 2 + 2) ≤ |p.2| := by
    rw [abs_of_neg hz0]
    have hh := hp.2.2.2
    change p.2 ≤ -(K * |p.1| ^ (c ^ 2 + 2)) at hh
    linarith only [hh]
  have hRadius : re p ≤ |p.1| := by
    rw [abs_of_neg hp.2.1]
    linarith only [hL0.2.2.2.2.2.1, hz0, hp.2.1]
  have hD0 : D ⊆ GarfExact.D0 := Rij276.regionK_subset_D0 hK
  have hD0p := hD0 hp
  have hcSq := b0Par_c_sq_mem n hn
  have hgarf := GarfR.garfinkleApproximationProposition_boundsFromExplicitFormulas c
    (hcSq.2 hcSq.1) hD0p
  have hg : ContDiffOn ℝ 2 (GarfExact.phi c) GarfExact.D0 :=
    (GarfExact.garfExact_smooth c).2.of_le (by norm_num)
  have hUdiff := hsol.2.1
  have hgV : EqOn (partialV D (GarfExact.phi c))
      (partialV GarfExact.D0 (GarfExact.phi c)) D :=
    fun z hz => (Model2.partialV_subset hD0 hUdiff hz
      (hg.differentiableOn (by norm_num) z (hD0 hz)))
  have hgVV : partialV D (partialV D (GarfExact.phi c)) p =
      partialV GarfExact.D0 (partialV GarfExact.D0 (GarfExact.phi c)) p := by
    rw [Calc.partialV_congr hgV hp]
    exact (Model2.partialV_subset hD0 hUdiff hp
      ((Calc.contDiffOn_partialV GarfExact.garfExact_uniqueDiff hg :
        ContDiffOn ℝ 1 (partialV GarfExact.D0 (GarfExact.phi c)) GarfExact.D0
      ).differentiableOn (by norm_num) p hD0p))
  have hφsmooth : ContDiffOn ℝ 2 φe D := hsol.2.2.2.2.1
  have hφV : EqOn (partialV D (fun z => φe z - GarfExact.phi c z))
      (fun z => partialV D φe z - partialV D (GarfExact.phi c) z) D := by
    intro z hz
    exact DoubleNull.partialV_sub (hUdiff z hz)
      (hφsmooth.differentiableOn (by norm_num) z hz)
      ((hg.mono hD0).differentiableOn (by norm_num) z hz)
  have herr : partialV D (partialV D (fun z => φe z - GarfExact.phi c z)) p =
      partialV D (partialV D φe) p -
        partialV GarfExact.D0 (partialV GarfExact.D0 (GarfExact.phi c)) p := by
    rw [Calc.partialV_congr hφV hp, DoubleNull.partialV_sub (hUdiff p hp), hgVV]
    · exact (Calc.contDiffOn_partialV hUdiff hφsmooth :
        ContDiffOn ℝ 1 (partialV D φe) D).differentiableOn (by norm_num) p hp
    · exact (Calc.contDiffOn_partialV hUdiff (hg.mono hD0) :
        ContDiffOn ℝ 1 (partialV D (GarfExact.phi c)) D).differentiableOn (by norm_num) p hp
  have hφ₂ : |partialV D (partialV D φe) p| ≤
      |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) +
        A * (re p * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2) - 1)) := by
    let f := partialV D (partialV D φe) p
    let g := partialV GarfExact.D0 (partialV GarfExact.D0 (GarfExact.phi c)) p
    have h := hscalar2.2.2.1
    rw [herr] at h
    change |f - g| ≤ _ at h
    change |f| ≤ _
    calc
      |f| = |g + (f - g)| := congrArg abs (by ring)
      _ ≤ |g| + |f - g| := abs_add_le g (f - g)
      _ ≤ _ := by simpa only [neg_div, mul_assoc] using add_le_add hgarf.2.2.2.1 h
  have hφ₁ : |partialV D φe p| ≤ A * (|p.1| * |p.2|) ^ (-(1 / 2 : ℝ)) := by
    simpa only [abs_mul, neg_div] using hscalar.2.1
  have hr₂ : |partialV D (partialV D re) p| ≤
      A * (re p * (|p.1| / |p.2|) ^ (c ^ 2 + 1)) := by
    simpa only [mul_assoc] using hscalar.2.2.2.2
  have hd : partialV D re p ≠ 0 := by linarith only [hL0.1]
  have heq : EqOn (bondiRadial D re φe) (bondiRadial D r φ) D := by
    intro z hz
    unfold bondiRadial
    rw [Calc.partialV_congr hr hz, Calc.partialV_congr hφ hz]
  rw [show bondiRadial D r (bondiRadial D r φ) p =
      bondiRadial D re (bondiRadial D re φe) p by
    change partialV D (bondiRadial D r φ) p / partialV D r p =
      partialV D (bondiRadial D re φe) p / partialV D re p
    rw [← Calc.partialV_congr heq hp, ← Calc.partialV_congr hr hp]]
  unfold bondiRadial
  rw [Cont180.partialV_div' (hUdiff p hp) hd (Cont180.dn_dφv hsol hp) (Cont180.dn_dA hsol hp)]
  rw [show ((partialV D (partialV D φe) p * partialV D re p -
      partialV D φe p * partialV D (partialV D re) p) / partialV D re p ^ 2) /
      partialV D re p = partialV D (partialV D φe) p / partialV D re p ^ 2 -
      partialV D φe p * partialV D (partialV D re) p / partialV D re p ^ 3 by
    field_simp <;> ring]
  exact o2D2_thetaRegionIQuotient (sq_nonneg c) hcSq.1.2.le hK hA.le hz hzs hs1
    hwidth hRadius hL0.1 hφ₁ hφ₂ hr₂

/-- Graph node O2-D2 (BG-CEPS §7.1): the Region I second Bondi
bound transfers to the common outgoing chart on the original glued
domain, including the matching edge. Both Bondi quotients cancel the
same positive outgoing Jacobian. -/
theorem o2D2_thetaBackgroundRegionI {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0,
        let c := b0c n
        let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c ^ 2)
        let D := B0.toUV n '' B0.b0D uIn
        let r := bgCommonRadius hn hΛ uIn
        let φ := bgCommonScalar hn hΛ uIn
        ∀ p ∈ regionK (c ^ 2) K uIn,
          |bondiRadial D r (bondiRadial D r φ) (B0.toUV n p)| ≤
            C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨U₀, hU₀, hU₀1, hU₀S, C, hC, H⟩ := o2D2_thetaBackgroundRegionI_raw hn hΛ
  let U := min U₀ (u9SourceCutoff hn hΛ)
  have hUU₀ : U ≤ U₀ := min_le_left _ _
  have hUU9 : U ≤ u9SourceCutoff hn hΛ := min_le_right _ _
  have hUS : U ≤ bgSourceCutoff hn hΛ := hUU₀.trans hU₀S
  refine ⟨U, lt_min hU₀ (u9SourceCutoff_spec hn hΛ).1, hUU₀.trans hU₀1, hUS, C, hC, ?_⟩
  intro uIn huIn c K D r φ p hp
  let S := B0.b0D uIn
  let R := regionK (c ^ 2) K uIn
  let r₀ := bgSourceRadius hn hΛ uIn
  let φ₀ := bgSourceScalar hn hΛ uIn
  let B := bondiRadial S r₀ φ₀
  let B' := bondiRadial R r₀ φ₀
  have huInS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUS).trans huIn.1, huIn.2⟩
  have hcut : |uIn| ≤ u9SourceCutoff hn hΛ := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1, hUU9]
  have hRaw := bgSource_solution hn hΛ uIn huInS
  have hSol := hRaw.1 2 le_rfl
  have hNonzero : ∀ q ∈ S, partialV S r₀ q ≠ 0 := by
    intro q hq
    have hmono := B0.b0Mono hΛ (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.2.2.2.2.1
      (fun z hz => (hSol.2.2.2.2.2.2 z hz).2.1)
      (fun u hu => (hRaw.2.1.1 (u, u) ⟨hu.1, le_rfl, hu.2⟩).2.mpr rfl)
      (fun u hu => (hRaw.2.1.2 (u, u) ⟨hu.1, le_rfl, hu.2⟩ rfl).1) q hq
    exact (show 0 < partialV S r₀ q from (by norm_num : (0 : ℝ) < 1 / 2).trans_le hmono.2.1).ne'
  have hr₂ : ContDiffOn ℝ 2 r₀ S := hSol.2.2.2.1.of_le (by norm_num)
  have hφ₂ : ContDiffOn ℝ 2 φ₀ S := hSol.2.2.2.2.1
  have hB : ContDiffOn ℝ 1 B S :=
    (Calc.contDiffOn_partialV hSol.2.1 hφ₂).div (Calc.contDiffOn_partialV hSol.2.1 hr₂) hNonzero
  let pull := fun (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) => f (z.1, B0.b0vOfV n z.2)
  let J := fun q : ℝ × ℝ => 2 * (n : ℝ) * |(B0.toUV n q).2| ^ (2 * (n : ℝ) - 1)
  have hJ (q : ℝ × ℝ) (hq : q ∈ S) : J q ≠ 0 := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hv := abs_pos.mpr (B0.b0Vchart_neg (n := n) hq.2.2).ne
    exact (mul_pos (by positivity : 0 < 2 * (n : ℝ)) (Real.rpow_pos_of_pos hv _)).ne'
  have hpull {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) {q : ℝ × ℝ} (hq : q ∈ S) :
      partialV D (pull f) (B0.toUV n q) = J q * partialV S f q :=
    (bgCommon_pullback_partials hn hΛ uIn huInS hf q hq).2
  have heq : EqOn (bondiRadial D r φ) (pull B) D := by
    rintro q ⟨z, hz, rfl⟩
    change partialV D (pull φ₀) (B0.toUV n z) / partialV D (pull r₀) (B0.toUV n z) = _
    rw [hpull (hφ₂.of_le (by norm_num)) hz, hpull (hr₂.of_le (by norm_num)) hz]
    have hl := (background_power_chart 2 hn).leftInvOn hz.2.2
    change _ = B (z.1, B0.b0vOfV n (B0.b0Vchart n z.2))
    rw [hl]
    exact mul_div_mul_left _ _ (hJ z hz)
  have hsub : R ⊆ S := bgSource_regionI_subset hn hΛ uIn
  have hpS := hsub hp
  have hpD : B0.toUV n p ∈ D := ⟨p, hpS, rfl⟩
  have hR : UniqueDiffOn ℝ R :=
    ((u9Source_spec hn hΛ (u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn))
      huIn.2 hcut).1 2 le_rfl).2.1
  have hrestrict {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) {q : ℝ × ℝ} (hq : q ∈ R) :
      partialV R f q = partialV S f q :=
    Model2.partialV_subset hsub hR hq (hf.differentiableOn (by norm_num) q (hsub hq))
  have hBrestrict : EqOn B' B R := by
    intro q hq
    unfold B' B bondiRadial
    rw [hrestrict (hφ₂.of_le (by norm_num)) hq, hrestrict (hr₂.of_le (by norm_num)) hq]
  have hsecond :
      bondiRadial D r (bondiRadial D r φ) (B0.toUV n p) =
        bondiRadial R r₀ B' p := by
    change partialV D (bondiRadial D r φ) (B0.toUV n p) /
      partialV D (pull r₀) (B0.toUV n p) = partialV R B' p / partialV R r₀ p
    rw [Calc.partialV_congr heq hpD, hpull hB hpS, hpull (hr₂.of_le (by norm_num)) hpS,
      Calc.partialV_congr hBrestrict hp, hrestrict hB hp, hrestrict (hr₂.of_le (by norm_num)) hp]
    exact mul_div_mul_left _ _ (hJ p hpS)
  rw [hsecond]
  exact H uIn ⟨(neg_le_neg hUU₀).trans huIn.1, huIn.2⟩ p hp

end CriticalCollapse.O2Chain
