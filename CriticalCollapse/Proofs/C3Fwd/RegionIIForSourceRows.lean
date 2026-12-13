module

public import CriticalCollapse.Proofs.C3Fwd.RegionIICurvePower
public import CriticalCollapse.Proofs.C3Fwd.RegionIISourceFactors
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.Reg41b.Geometry
public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Elem B0 Upg277

/-- H4-RII source integral (H4-CHECK L173–194) for specified background
fields. The coefficient and cutoffs are chosen before the cone. The
analytic inputs are exactly the physical rows used in the estimate. -/
theorem h4Area_regionIIIntegral_for_source_rows
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (CI : ℝ) (hCI : 0 < CI) :
    ∃ U A : ℝ, 0 < U ∧ 0 < A ∧
    ∀ uIn : ℝ, |uIn| ≤ U → uIn < 0 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω p / dV r p
      let logQ := fun p => Real.log (Ω p)
      IsDoubleNullSolution 4 Λ D Ω r φ →
      (∀ p ∈ D, 0 < r p) →
      (∀ p ∈ D,
        -- `C0 estimates II`
        CI⁻¹ * |p.1| ≤ r p ∧ r p ≤ CI * |p.1| ∧
        CI⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ CI * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        CI⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        CI⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ CI * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ CI * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ CI * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ CI * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) →
      (∀ p ∈ D, |r p+p.1/2| ≤ CI*|p.1|^(b0c n^2+2) ∧
        |dU r p+1/2| ≤ CI*|p.1|^(2:ℕ)) →
      let curve := fun V => uCurve (b0c n) Λ (-|V|^(2*n))
        ∀ p ∈ D,
          (∫ t in p.1..curve p.2,
            |((partialV D)^[3] (fun q => partialV D r q*partialU D φ q/
              (2*Real.sqrt (r q)))) (t,p.2)|) ≤
            A*(((h4RiiMonomials n).map
              (fun m => if 0 < m.1+1 then |p.1|^(m.1+1) else 1)).sum+|p.2|^(h4RiiBeta n)) := by
  obtain ⟨c0,hc0,hPower⟩ := h4Rii_curve_exact_power n hn Λ hΛ
  let c := b0c n
  let w := c^2+1
  let C := max 2 CI
  let B := 10*(1+|Λ|)*C^2
  let δ := (1/(4*C))^(w⁻¹)
  let P := b0K n Λ ^ (-(1/(c^2+1)))
  let U := min 1 (min δ (P/2))
  have hn1 : 1 ≤ n := by omega
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hC : 2 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  have hC' : CI ≤ C := le_max_right _ _
  have hCB : C ≤ B := by
    dsimp only [B]
    nlinarith only [hC,abs_nonneg Λ,mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hc2 := b0c_sq_eq n hn
  have hc21 : c^2 ≤ 1 := by
    change b0c n^2 ≤ 1
    rw [hc2,div_le_iff₀ (show 0 < 2*(n:ℝ) by positivity)]
    linarith
  have hw : 0 < w := by dsimp only [w]; positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδpow : δ^w = 1/(4*C) := Real.rpow_inv_rpow (by positivity) hw.ne'
  have hP : 0 < P := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  have hU : 0 < U := lt_min zero_lt_one (lt_min hδ (half_pos hP))
  obtain ⟨A,hA,hInt⟩ := h4Rii_exponentBookkeeping_domain_of_inputs n c0 B hnR hc0 (hC.trans hCB)
  refine ⟨U,A,hU,hA,?_⟩
  intro uIn huAbs huIn Ω r φ D uC dU dV gammaQ logQ hsol4 hpos hRows hPrelim curve p hp
  dsimp only [uC,dU,dV,gammaQ,logQ] at hRows hPrelim
  have hu1 : |uIn| ≤ 1 := huAbs.trans (min_le_left _ _)
  have huδ : |uIn| ≤ δ := huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huP : |uIn| ≤ P/2 := huAbs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (huP.trans_lt (by linarith only [hP]))
  have hGeom (q : ℝ × ℝ) := reg41_region_iff hn1 (uIn := uIn) hΛ (p := q)
  obtain ⟨hpIn,hpU,hpC,hpV⟩ := (hGeom p).mp hp
  have ha : curve p.2 < 0 := SmallB151.uCurve_neg hΛ.ne
    (neg_neg_of_pos (pow_pos (abs_pos.mpr hpV.ne) _)).ne
  have hD : D = regionIIV n c Λ uIn := (B0ChainA.hyp51_frozen_chart hn Λ uIn).1
  have hRay := RiiOwnerB.regionIIV_horizontal hn hc2 hΛ (hD ▸ hp)
  have hRay' : p.1 ≤ curve p.2 ∧ ∀ t ∈ Icc p.1 (curve p.2), (t,p.2) ∈ D := by
    simpa only [curve,hD] using hRay
  have hV1 : |p.2| ≤ 1 := by
    have hpShape := hP1 p.1 ⟨hpIn,hpU⟩
    have hAxis : b0VGamma n p.1 ≤ b0VC n Λ p.1 :=
      (b0Vchart_le_iff hn1 hpU (b0vC_neg n hΛ hpU)).mpr hpShape.le
    have hpAbs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpU,abs_of_neg huIn]
      linarith only [hpIn]
    have hAxis1 : -1 ≤ b0VGamma n p.1 :=
      neg_le_neg (Real.rpow_le_one (abs_nonneg _) (hpAbs.trans hu1) (by positivity))
    rw [abs_of_neg hpV]
    linarith only [hAxis1,hAxis,hpC]
  have hSmall : ∀ q ∈ D, C*|q.1|^w ≤ 1/4 := by
    intro q hq
    obtain ⟨hqi,hqU,_,_⟩ := (hGeom q).mp hq
    have hqAbs : |q.1| ≤ |uIn| := by
      rw [abs_of_neg hqU,abs_of_neg huIn]
      linarith only [hqi]
    calc C*|q.1|^w ≤ C*δ^w := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow (abs_nonneg _) (hqAbs.trans huδ) hw.le) hCpos.le
      _ = 1/4 := by rw [hδpow]; field_simp
  have hNegV : -|p.2| = p.2 := by rw [abs_of_neg hpV,neg_neg]
  have hNegU : -|p.1| = p.1 := by rw [abs_of_neg hpU,neg_neg]
  have hNegA : -|curve p.2| = curve p.2 := by rw [abs_of_neg ha,neg_neg]
  have hAU : |curve p.2| ≤ |p.1| := by
    rw [abs_of_neg ha,abs_of_neg hpU]
    linarith only [hRay'.1]
  have hh := hInt |p.1| |curve p.2| |p.2| D Λ Ω r φ (abs_pos.mpr hpV.ne)
    hV1 (hPower p.2).ge hAU hsol4 (reg41_subset_closure_interior hn1 hΛ) hpos
  rw [hNegU,hNegA,hNegV] at hh
  have hIncrease {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ CI*x) : y ≤ C*x :=
    hy.trans (mul_le_mul_of_nonneg_right hC' hx)
  have hLower {x y : ℝ} (hx : 0 ≤ x) (hy : CI⁻¹*x ≤ y) : C⁻¹*x ≤ y :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hCI hC') hx).trans hy
  have hCurveEq (V : ℝ) : b0vOfV n V = -|V|^(2*n) := by
    unfold b0vOfV
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hFactors (q : ℝ × ℝ) (hq : q ∈ D) := by
    obtain ⟨hqi,hqU,_,hqV⟩ := (hGeom q).mp hq
    have hq1 : |q.1| ≤ 1 := by
      rw [abs_of_neg hqU,abs_of_neg huIn] at *
      linarith only [hqi,hu1]
    have hcv : curve q.2 < 0 := SmallB151.uCurve_neg hΛ.ne
      (neg_neg_of_pos (pow_pos (abs_pos.mpr hqV.ne) _)).ne
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
      h16,h17,h18,h19,h20,h21,h22,h23,h24⟩ := hRows q hq
    have hpre := hPrelim q hq
    have hsqrt : Real.sqrt (c^2) = c := Real.sqrt_sq (b0Par_c_pos n hn).le
    apply h4Rii_paper_pointwise_to_factors (n := (n:ℝ)) (curve := curve) hsol4
      (reg41_subset_closure_interior hn1 hΛ) hq (sq_nonneg c) hc21 hC hqU hq1 hqV hcv
      (hSmall q hq)
    · refine ⟨hIncrease (by positivity) hpre.1,?_⟩
      exact hIncrease (sq_nonneg _) hpre.2
    · simp only [hsqrt]
      simp only [b0alpha,hCurveEq] at h8 h12 h13 h17 h18 h19 h20 h21 h22 h23 h24
      exact ⟨hLower (by positivity) h0,hIncrease (by positivity) h1,
        hLower ((inv_nonneg).mpr (by positivity)) h2,hIncrease ((inv_nonneg).mpr (by positivity)) h3,
        hLower (by positivity) h4,hIncrease (by positivity) h5,hLower (by positivity) h6,
        hIncrease (by positivity) h7,hIncrease (by positivity) h8,hIncrease (by positivity) h9,
        hIncrease (by positivity) h10,hIncrease (by positivity) h11,hIncrease (by positivity) h12,
        hIncrease (by positivity) h13,hIncrease (by positivity) h14,hIncrease (by positivity) h15,
        hIncrease (by positivity) h16,hIncrease (by positivity) h17,hIncrease (by positivity) h18,
        hIncrease (by positivity) h19,hIncrease (by positivity) h20,hIncrease (by positivity) h21,
        hIncrease (by positivity) h22,hIncrease (by positivity) h23,hIncrease (by positivity) h24⟩
  have hFact (t : ℝ) (ht : t ∈ Icc p.1 (curve p.2)) := hFactors (t,p.2) (hRay'.2 t ht)
  apply hh hRay'.2 (fun t ht => (hFact t ht).1)
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.1
  · intro t ht
    have h := (hRows (t,p.2) (hRay'.2 t ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [← hc2]
    change |partialV D (partialV D (partialV D (partialV D r))) (t,p.2)| ≤ _
    simp only [sourceMonomial,Real.rpow_zero,mul_one,one_mul]
    simp only [hCurveEq] at h
    have hsize : 0 ≤ |t|^(4*c^2+5)+
        |t|^(c^2+2)*|p.2|^((n:ℝ)-2)*|curve p.2|^(-(1/2:ℝ))+|p.2|^((n:ℝ)-3) := by
      positivity
    apply h.trans
    have hhalf : (-1/2:ℝ) = -(1/2:ℝ) := by ring
    simpa only [hhalf,curve,c] using mul_le_mul_of_nonneg_right (hC'.trans hCB) hsize
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.2.2.2.2.1
  · intro t ht
    simpa only [← hc2] using (hFact t ht).2.2.2.2.2.2.2.2.2.2.2.2.1

end CriticalCollapse.C3Fwd
