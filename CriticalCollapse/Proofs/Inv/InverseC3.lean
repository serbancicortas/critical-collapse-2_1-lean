module

public import CriticalCollapse.Proofs.Inv.INVp
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

/-!
# Inverse regularity for the area-radius change of parameter

The inverse of the ray map `χ(x) = r(u₁,u₁+x)` gives the change of parameter.
Derivatives are taken within the closed intervals.
-/

namespace CriticalCollapse
namespace Inv

open Set Filter Topology YClass

/-- Graph node GT-CT-INVp: a positive derivative on the closed
ray interval makes its image the interval between the endpoint values, and its inverse is C³. -/
theorem gtCtInvp_inverseC3 {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {χ : ℝ → ℝ}
    (hχ : ContDiffOn ℝ 3 χ (Icc 0 L)) (hχ0 : χ 0 = 0)
    (hχ' : ∀ x ∈ Icc (0 : ℝ) L, 1 / H ≤ derivWithin χ (Icc 0 L) x) :
    ∃ h : ℝ → ℝ,
      InvOn h χ (Icc 0 L) (Icc 0 (χ L)) ∧
      MapsTo h (Icc 0 (χ L)) (Icc 0 L) ∧
      ContDiffOn ℝ 3 h (Icc 0 (χ L)) := by
  have hI : (Icc (0 : ℝ) L).OrdConnected := ordConnected_Icc
  have hIn : (Icc (0 : ℝ) L).Nontrivial := ⟨0, left_mem_Icc.mpr hL.le, L,
    right_mem_Icc.mpr hL.le, by linarith⟩
  have hpos : ∀ x ∈ Icc (0 : ℝ) L, 0 < derivWithin χ (Icc 0 L) x := by
    intro x hx
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / H) (hχ' x hx)
  let D := CriticalCollapse.Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    hI hIn hχ (by norm_num) hpos
  have himage : χ '' Icc (0 : ℝ) L = Icc 0 (χ L) := by
    simpa [hχ0] using hχ.continuousOn.image_Icc_of_monotoneOn hL.le
      D.strictMonoOn.monotoneOn
  refine ⟨Function.invFunOn χ (Icc 0 L), ?_⟩
  constructor
  · constructor
    · exact D.leftInvOn
    · intro y hy
      exact D.rightInvOn (by rw [himage]; exact hy)
  · constructor
    · intro y hy
      exact D.mapsTo_inv (by rw [himage]; exact hy)
    · rw [← himage]
      exact D.contDiffOn_inv

/-- Graph node GT-CT-INVp: the second and third within-interval
derivatives of an inverse are determined by differentiating `h ∘ χ = id`. -/
theorem gtCtInvp_inverseDerivativeFormulas {I J : Set ℝ} {χ h : ℝ → ℝ}
    (D : CriticalCollapse.DoubleNull.IsIncrDiffeoOn 3 χ h I J) :
    ∀ x ∈ I,
      iteratedDerivWithin 2 h J (χ x) =
          -iteratedDerivWithin 2 χ I x / (derivWithin χ I x) ^ 3 ∧
      iteratedDerivWithin 3 h J (χ x) =
          -iteratedDerivWithin 3 χ I x / (derivWithin χ I x) ^ 4 +
            3 * (iteratedDerivWithin 2 χ I x) ^ 2 / (derivWithin χ I x) ^ 5 := by
  intro x hx
  have hApos := D.derivWithin_pos (by norm_num) hx
  have hA : derivWithin χ I x ≠ 0 := hApos.ne'
  have hy : χ x ∈ J := D.mapsTo hx
  have hfirst := D.derivWithin_inv_eq (by norm_num) hy
  rw [D.leftInvOn hx] at hfirst
  have hχ2 := D.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hh2 := D.contDiffOn_inv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hcomp2 := iteratedDerivWithin_comp_two
    (hh2.contDiffWithinAt hy)
    (hχ2.contDiffWithinAt hx) D.uniqueDiffOn' D.uniqueDiffOn hx D.mapsTo
  have hcomp2zero : iteratedDerivWithin 2 (h ∘ χ) I x = 0 := by
    change iteratedDerivWithin 2 (fun z => h (χ z)) I x = 0
    rw [iteratedDerivWithin_congr (fun z hz => D.leftInvOn hz) hx]
    change iteratedDerivWithin 2 id I x = 0
    rw [iteratedDerivWithin_id (h := D.uniqueDiffOn) hx]
    norm_num
  rw [hcomp2zero] at hcomp2
  have hsecond : iteratedDerivWithin 2 h J (χ x) =
      -iteratedDerivWithin 2 χ I x / (derivWithin χ I x) ^ 3 := by
    rw [hfirst] at hcomp2
    field_simp [hA] at hcomp2 ⊢
    nlinarith
  have hcomp3 := iteratedDerivWithin_comp_three
    (D.contDiffOn_inv.contDiffWithinAt hy)
    (D.contDiffOn.contDiffWithinAt hx) D.uniqueDiffOn' D.uniqueDiffOn hx D.mapsTo
  have hcomp3zero : iteratedDerivWithin 3 (h ∘ χ) I x = 0 := by
    change iteratedDerivWithin 3 (fun z => h (χ z)) I x = 0
    rw [iteratedDerivWithin_congr (fun z hz => D.leftInvOn hz) hx]
    change iteratedDerivWithin 3 id I x = 0
    rw [iteratedDerivWithin_id (h := D.uniqueDiffOn) hx]
    norm_num
  rw [hcomp3zero] at hcomp3
  have hthird : iteratedDerivWithin 3 h J (χ x) =
      -iteratedDerivWithin 3 χ I x / (derivWithin χ I x) ^ 4 +
        3 * (iteratedDerivWithin 2 χ I x) ^ 2 / (derivWithin χ I x) ^ 5 := by
    rw [hfirst, hsecond] at hcomp3
    field_simp [hA] at hcomp3 ⊢
    nlinarith
  exact ⟨hsecond, hthird⟩

/-- Graph node GT-CT-INVp: the source C³ norm and reciprocal
derivative bound control both the image endpoint and the length of the original ray interval. -/
theorem gtCtInvp_inverseReach_le {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {χ : ℝ → ℝ}
    (hχ : ContDiffOn ℝ 3 χ (Icc 0 L)) (hχ0 : χ 0 = 0)
    (hχNorm : ckNorm 3 L χ ≤ H)
    (hχ' : ∀ x ∈ Icc (0 : ℝ) L, 1 / H ≤ derivWithin χ (Icc 0 L) x) :
    χ L ≤ H ∧ L ≤ H ^ 2 := by
  have hχL := abs_le_ckNorm (j := 0) hχ (by norm_num)
    (right_mem_Icc.mpr hL.le)
  have hχLupper : χ L ≤ H := le_trans (le_abs_self _) (hχL.trans hχNorm)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope χ hL hχ.continuousOn
    ((hχ.differentiableOn (by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0))).mono
      Ioo_subset_Icc_self)
  have hcInterior : c ∈ interior (Icc (0 : ℝ) L) := by simpa using hc
  have hmem : Icc (0 : ℝ) L ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hcInterior
  have hslopeWithin : derivWithin χ (Icc 0 L) c = (χ L - χ 0) / (L - 0) := by
    rw [derivWithin_of_mem_nhds hmem]
    exact hslope
  have hcI : c ∈ Icc (0 : ℝ) L := ⟨hc.1.le, hc.2.le⟩
  have hlower := hχ' c hcI
  rw [hslopeWithin, hχ0] at hlower
  simp only [sub_zero] at hlower
  constructor
  · exact hχLupper
  · have hscaled : 1 ≤ H * (χ L / L) := by
      calc
        1 = H * (1 / H) := by field_simp
        _ ≤ H * (χ L / L) := mul_le_mul_of_nonneg_left hlower hH.le
    have hLprod : L ≤ H * χ L := by
      calc
        L = 1 * L := by ring
        _ ≤ (H * (χ L / L)) * L := mul_le_mul_of_nonneg_right hscaled hL.le
        _ = H * χ L := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hχLupper hH.le
    nlinarith [hLprod, hmul]

/-- Graph node GT-CT-INVp: the inverse of a ray map whose `C³`
norm is at most `H`, whose derivative is at least `1/H`, and whose source interval has length at
most `H²`, has `C³` norm at most `max(H²,H⁴,H⁵+3H⁷)`. -/
theorem gtCtInvp_inverseCkBound {L R H : ℝ} {χ h : ℝ → ℝ}
    (D : CriticalCollapse.DoubleNull.IsIncrDiffeoOn 3 χ h (Icc 0 L) (Icc 0 R))
    (hH : 0 < H) (hL : L ≤ H ^ 2)
    (hχNorm : ckNorm 3 L χ ≤ H)
    (hχ' : ∀ x ∈ Icc (0 : ℝ) L, 1 / H ≤ derivWithin χ (Icc 0 L) x) :
    ckNorm 3 R h ≤ max (H ^ 2) (max (H ^ 4) (H ^ 5 + 3 * H ^ 7)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := D.nontrivial
  rcases ha with ⟨ha0, haL⟩
  rcases hb with ⟨hb0, hbL⟩
  have hLpos : 0 < L := by
    have hLnonneg : 0 ≤ L := le_trans ha0 haL
    by_contra hn
    have hLnonpos : L ≤ 0 := le_of_not_gt hn
    have haEq : a = 0 := by linarith
    have hbEq : b = 0 := by linarith
    exact hab (haEq.trans hbEq.symm)
  have hHge1 : 1 ≤ H := by
    have hzero : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hLpos.le
    have hAabs := abs_le_ckNorm (j := 1) D.contDiffOn (by norm_num) hzero
    have hAupper : derivWithin χ (Icc 0 L) 0 ≤ H := by
      rw [iteratedDerivWithin_one] at hAabs
      exact (abs_le.mp (hAabs.trans hχNorm)).2
    have hlower := hχ' 0 hzero
    have hineq : 1 / H ≤ H := le_trans hlower hAupper
    have := (div_le_iff₀ hH).1 hineq
    nlinarith
  have hTnonneg : 0 ≤ max (H ^ 2) (max (H ^ 4) (H ^ 5 + 3 * H ^ 7)) := by positivity
  refine ckNorm_le hTnonneg ?_
  intro j hj y hy
  have hx : h y ∈ Icc (0 : ℝ) L := D.mapsTo_inv hy
  have hxy : χ (h y) = y := D.rightInvOn hy
  have hApos := lt_of_lt_of_le (by positivity : 0 < 1 / H) (hχ' (h y) hx)
  have hAlo := hχ' (h y) hx
  have hAabs := abs_le_ckNorm (j := 1) D.contDiffOn (by norm_num) hx
  have hBabs := abs_le_ckNorm (j := 2) D.contDiffOn (by norm_num) hx
  have hCabs := abs_le_ckNorm (j := 3) D.contDiffOn (by norm_num) hx
  have hBupper : |iteratedDerivWithin 2 χ (Icc 0 L) (h y)| ≤ H := hBabs.trans hχNorm
  have hCupper : |iteratedDerivWithin 3 χ (Icc 0 L) (h y)| ≤ H := hCabs.trans hχNorm
  have hformula := gtCtInvp_inverseDerivativeFormulas D (h y) hx
  have hfirst := D.derivWithin_inv_eq (by norm_num) hy
  rw [hxy] at hformula
  have hAinv : (derivWithin χ (Icc 0 L) (h y))⁻¹ ≤ H := by
    have hmul : 1 ≤ derivWithin χ (Icc 0 L) (h y) * H := by
      calc
        1 = (1 / H) * H := by field_simp
        _ ≤ derivWithin χ (Icc 0 L) (h y) * H := mul_le_mul_of_nonneg_right hAlo hH.le
    have hdiv : 1 / derivWithin χ (Icc 0 L) (h y) ≤ H :=
      (div_le_iff₀ hApos).2 (by nlinarith [hmul])
    simpa only [one_div] using hdiv
  have hsecondBound : |iteratedDerivWithin 2 h (Icc 0 R) y| ≤ H ^ 4 := by
    rw [hformula.1]
    have hA3 : (1 / H) ^ 3 ≤ (derivWithin χ (Icc 0 L) (h y)) ^ 3 := by
      gcongr
    have hden : H ≤ H ^ 4 * (derivWithin χ (Icc 0 L) (h y)) ^ 3 := by
      calc
        H = H ^ 4 * (1 / H) ^ 3 := by field_simp [ne_of_gt hH]
        _ ≤ H ^ 4 * (derivWithin χ (Icc 0 L) (h y)) ^ 3 :=
          mul_le_mul_of_nonneg_left hA3 (by positivity)
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hApos _)]
    exact (div_le_iff₀ (pow_pos hApos _)).2 (le_trans hBupper hden)
  have hthirdBound : |iteratedDerivWithin 3 h (Icc 0 R) y| ≤ H ^ 5 + 3 * H ^ 7 := by
    rw [hformula.2]
    have hA4 : (1 / H) ^ 4 ≤ (derivWithin χ (Icc 0 L) (h y)) ^ 4 := by gcongr
    have hA5 : (1 / H) ^ 5 ≤ (derivWithin χ (Icc 0 L) (h y)) ^ 5 := by gcongr
    have hden1 : H ≤ H ^ 5 * (derivWithin χ (Icc 0 L) (h y)) ^ 4 := by
      calc
        H = H ^ 5 * (1 / H) ^ 4 := by field_simp [ne_of_gt hH]
        _ ≤ H ^ 5 * (derivWithin χ (Icc 0 L) (h y)) ^ 4 :=
          mul_le_mul_of_nonneg_left hA4 (by positivity)
    have hden2 : H ^ 2 ≤ H ^ 7 * (derivWithin χ (Icc 0 L) (h y)) ^ 5 := by
      calc
        H ^ 2 = H ^ 7 * (1 / H) ^ 5 := by field_simp [ne_of_gt hH]
        _ ≤ H ^ 7 * (derivWithin χ (Icc 0 L) (h y)) ^ 5 :=
          mul_le_mul_of_nonneg_left hA5 (by positivity)
    have hterm1 : |iteratedDerivWithin 3 χ (Icc 0 L) (h y)| /
        (derivWithin χ (Icc 0 L) (h y)) ^ 4 ≤ H ^ 5 :=
      (div_le_iff₀ (pow_pos hApos _)).2 (le_trans hCupper hden1)
    have hterm2 : 3 * (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2 /
        (derivWithin χ (Icc 0 L) (h y)) ^ 5 ≤ 3 * H ^ 7 := by
      apply (div_le_iff₀ (pow_pos hApos _)).2
      have hBsquare : (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2 ≤ H ^ 2 := by
        have habs := abs_le.mp hBupper
        nlinarith [sq_nonneg (iteratedDerivWithin 2 χ (Icc 0 L) (h y))]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hBsquare hden2)
        (by norm_num : 0 ≤ (3 : ℝ))
      nlinarith
    calc
      abs ((-iteratedDerivWithin 3 χ (Icc 0 L) (h y) /
          (derivWithin χ (Icc 0 L) (h y)) ^ 4) +
        3 * (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2 /
          (derivWithin χ (Icc 0 L) (h y)) ^ 5)
          ≤ abs ((-iteratedDerivWithin 3 χ (Icc 0 L) (h y)) /
            (derivWithin χ (Icc 0 L) (h y)) ^ 4) +
              |3 * (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2 /
                (derivWithin χ (Icc 0 L) (h y)) ^ 5| := abs_add_le _ _
      _ = abs (iteratedDerivWithin 3 χ (Icc 0 L) (h y)) /
            (derivWithin χ (Icc 0 L) (h y)) ^ 4 +
          3 * (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2 /
            (derivWithin χ (Icc 0 L) (h y)) ^ 5 := by
              rw [abs_div, abs_neg, abs_of_pos (pow_pos hApos _), abs_div,
                abs_of_nonneg (by positivity : 0 ≤ 3 *
                  (iteratedDerivWithin 2 χ (Icc 0 L) (h y)) ^ 2),
                abs_of_pos (pow_pos hApos _)]
      _ ≤ H ^ 5 + 3 * H ^ 7 := add_le_add hterm1 hterm2
  cases j with
  | zero =>
      simp only [iteratedDerivWithin_zero]
      have hlo := hx.1
      have hhi := hx.2
      have habs : |h y| ≤ L := abs_le.mpr ⟨by linarith, hhi⟩
      have hbound : |h y| ≤ H ^ 2 := habs.trans hL
      exact le_trans hbound (le_max_left _ _)
  | succ j =>
      cases j with
      | zero =>
          have hbound : |iteratedDerivWithin 1 h (Icc 0 R) y| ≤ H := by
            rw [iteratedDerivWithin_one, hfirst]
            exact abs_le.mpr ⟨by nlinarith [inv_pos.mpr hApos], hAinv⟩
          exact le_trans hbound (by
            have : H ≤ H ^ 2 := by nlinarith [hHge1]
            exact this.trans (le_max_left _ _))
      | succ j =>
          cases j with
          | zero => exact le_trans hsecondBound (le_trans (le_max_left _ _) (le_max_right _ _))
          | succ j =>
              cases j with
              | zero =>
                  exact le_trans hthirdBound (le_trans (le_max_right _ _) (le_max_right _ _))
              | succ j => omega

/-- Graph node GT-CT-INVp: the outgoing trace in the area-radius
parameter has a `𝒴_α` bound with a constant depending only on `(α,H)`. -/
theorem gtCtInvp_trace_r (α H : ℝ) (hα : 1 / 2 < α ∧ α < 1) (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (φ : ℝ × ℝ → ℝ), MemXAlpha α δ φ →
      ∀ u₁ ∈ Ico (0 : ℝ) δ, ∀ χ : ℝ → ℝ,
        ContDiffOn ℝ 3 χ (Icc 0 (δ - u₁)) → χ 0 = 0 →
        ckNorm 3 (δ - u₁) χ ≤ H →
        (∀ x ∈ Icc (0 : ℝ) (δ - u₁),
          1 / H ≤ derivWithin χ (Icc 0 (δ - u₁)) x) →
        ∃ h : ℝ → ℝ, InvOn h χ (Icc 0 (δ - u₁)) (Icc 0 (χ (δ - u₁))) ∧
          MapsTo h (Icc 0 (χ (δ - u₁))) (Icc 0 (δ - u₁)) ∧
          MemY α (χ (δ - u₁)) (outgoingTraceData φ u₁ ∘ h) ∧
          yNorm α (χ (δ - u₁)) (outgoingTraceData φ u₁ ∘ h) ≤
            C * (2 ^ 2 * xAlphaNorm α δ φ) := by
  let Q := max (H ^ 2) (max (H ^ 4) (H ^ 5 + 3 * H ^ 7))
  let e := 1 - (α - 1 / 2)
  let C := max 1 (H ^ e) * (Centre.y2sCY (1 / H) H Q α + Q)
  have hQ : 0 ≤ Q := by positivity
  have hCY : 0 ≤ Centre.y2sCY (1 / H) H Q α := by
    unfold Centre.y2sCY Centre.y2sCh
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro δ φ hφ u₁ hu χ hχ hχ0 hχNorm hχ'
  have hL : 0 < δ - u₁ := by
    rcases hu with ⟨hu0, huδ⟩
    linarith
  let I : Set ℝ := Icc (0 : ℝ) (δ - u₁)
  let R : ℝ := χ (δ - u₁)
  let h : ℝ → ℝ := Function.invFunOn χ I
  have hI : I.OrdConnected := by dsimp [I]; exact ordConnected_Icc
  have hIn : I.Nontrivial := by
    refine ⟨0, ?_, δ-u₁, ?_, ?_⟩
    · simp [I, hL.le]
    · exact ⟨le_of_lt hL, le_rfl⟩
    · linarith
  have hpos : ∀ x ∈ I, 0 < derivWithin χ I x := by
    intro x hx
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / H) (hχ' x (by simpa [I] using hx))
  have D₀ := CriticalCollapse.Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    hI hIn hχ (by norm_num) hpos
  have himage : χ '' I = Icc (0 : ℝ) R := by
    simpa [I, R, hχ0] using
      hχ.continuousOn.image_Icc_of_monotoneOn hL.le D₀.strictMonoOn.monotoneOn
  have D : CriticalCollapse.DoubleNull.IsIncrDiffeoOn 3 χ h I (Icc 0 R) := by
    simpa only [himage] using D₀
  have hReach := gtCtInvp_inverseReach_le hL hH hχ hχ0 hχNorm (by simpa [I] using hχ')
  have hRpos : 0 < R := by
    have hzero : (0 : ℝ) ∈ I := by simpa [I] using left_mem_Icc.mpr hL.le
    have hLmem : δ - u₁ ∈ I := by exact ⟨le_of_lt hL, le_rfl⟩
    have hlt := D₀.strictMonoOn hzero hLmem hL
    simpa [R, hχ0] using hlt
  have hHge1 : 1 ≤ H := by
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) (δ - u₁) := ⟨le_rfl, hL.le⟩
    have hAabs := abs_le_ckNorm (j := 1) hχ (by norm_num) hzero
    rw [iteratedDerivWithin_one] at hAabs
    have hAupper : derivWithin χ (Icc 0 (δ-u₁)) 0 ≤ H :=
      (abs_le.mp (hAabs.trans hχNorm)).2
    have hineq : 1 / H ≤ H := le_trans (hχ' 0 hzero) hAupper
    nlinarith [(div_le_iff₀ hH).1 hineq]
  have hInv : InvOn h χ I (Icc 0 R) := ⟨D.leftInvOn, D.rightInvOn⟩
  have hMaps : MapsTo h (Icc 0 R) I := D.mapsTo_inv
  have hzeroI : (0 : ℝ) ∈ I := by change (0 : ℝ) ∈ Icc 0 (δ-u₁); exact ⟨le_rfl, hL.le⟩
  have hEndI : δ-u₁ ∈ I := by change δ-u₁ ∈ Icc 0 (δ-u₁); exact ⟨le_of_lt hL, le_rfl⟩
  have h0 : h 0 = 0 := by
    have := D.leftInvOn (x := 0) hzeroI
    simpa [hχ0, I] using this
  have hEnd : h R = δ - u₁ := by
    have := D.leftInvOn (x := δ - u₁) hEndI
    simpa [R, I] using this
  have hderiv : ∀ y ∈ Icc (0 : ℝ) R,
      1 / H ≤ derivWithin h (Icc 0 R) y ∧ derivWithin h (Icc 0 R) y ≤ H := by
    intro y hy
    have hx := D.mapsTo_inv hy
    have hApos := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / H) (hχ' _ (by simpa [I] using hx))
    have hAlo := hχ' (h y) (by simpa [I] using hx)
    have hAabs := abs_le_ckNorm (j := 1) hχ (by norm_num) (by simpa [I] using hx)
    rw [iteratedDerivWithin_one] at hAabs
    have hAup : derivWithin χ I (h y) ≤ H := (abs_le.mp (hAabs.trans hχNorm)).2
    have hInvDeriv := D.derivWithin_inv_eq (by norm_num) hy
    constructor
    · rw [hInvDeriv]
      simpa only [one_div] using one_div_le_one_div_of_le hApos hAup
    · rw [hInvDeriv]
      have hmul : 1 ≤ derivWithin χ I (h y) * H := by
        calc
          1 = (1 / H) * H := by field_simp
          _ ≤ derivWithin χ I (h y) * H :=
            mul_le_mul_of_nonneg_right (by simpa [I] using hAlo) hH.le
      have hdiv : 1 / derivWithin χ I (h y) ≤ H :=
        (div_le_iff₀ hApos).2 (by nlinarith [hmul])
      simpa only [one_div] using hdiv
  have hInvNorm := gtCtInvp_inverseCkBound D hH hReach.2 hχNorm (by simpa [I] using hχ')
  have hAB : 1 / H ≤ H := (div_le_iff₀ hH).2 (by nlinarith [hHge1])
  have hMemNorm := gtCtInvp_trace_reparam hφ hu (by positivity) hAB
    hRpos D.contDiffOn_inv h0 hEnd hderiv (by simpa only [Q] using hInvNorm)
  refine ⟨h, ?_, ?_, hMemNorm.1, ?_⟩
  · simpa [I, R] using hInv
  · simpa [I, R] using hMaps
  · have hepos : 0 < e := by dsimp [e]; linarith [hα.2]
    have hpow : R ^ e ≤ H ^ e := Real.rpow_le_rpow hRpos.le hReach.1 hepos.le
    have hfactor : max 1 (R ^ e) * (Centre.y2sCY (1 / H) H Q α + Q) ≤ C := by
      dsimp [C, e]
      gcongr
    have hscale : 0 ≤ (2 ^ 2 : ℝ) * xAlphaNorm α δ φ := by
      unfold xAlphaNorm
      exact mul_nonneg (by positivity) (add_nonneg
        (fieldCkNorm_nonneg 2 (triangle 0 δ) φ)
        (fieldCombinedSemi_nonneg 2 (α - 1 / 2) α (triangle 0 δ) φ))
    calc
      yNorm α R (outgoingTraceData φ u₁ ∘ h) ≤
          max 1 (R ^ e) * (Centre.y2sCY (1 / H) H Q α + Q) *
            (2 ^ 2 * xAlphaNorm α δ φ) := by
          simpa [Q, e] using hMemNorm.2
      _ ≤ C * (2 ^ 2 * xAlphaNorm α δ φ) :=
          mul_le_mul_of_nonneg_right hfactor hscale

end Inv
end CriticalCollapse
