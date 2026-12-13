module

public import CriticalCollapse.Proofs.Skel.RR_64_D
public import CriticalCollapse.Proofs.Skel.IIF_GAM
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.Skel.RIIE1_CIN
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem NCData

set_option autoImplicit false

/-- Assemble the RR-64-D estimates on a common admissible loss range. The audited
interface supplies the pointwise supplier estimates on the chosen strip. -/
theorem RR_64_D_of_skel (h_IIF_GAM : Skel.IIF_GAM) (h_IIF_PHI : Skel.IIF_PHI)
    (h_IIF_R : Skel.IIF_R) (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD)
    (h_RIIE1_CIN : Skel.RIIE1_CIN) : Skel.RR_64_D := by
  intro n hn Λ hΛ c α
  -- O2-D2 and IIF-GAM fix their loss cutoffs before choosing Λ.
  obtain ⟨ηD, hηD, hηDmax, _⟩ := h_O2_D2 n hn
  obtain ⟨ηG, hηG, _, _⟩ := h_IIF_GAM n hn
  obtain ⟨ηP, hηP, _, _⟩ := h_IIF_PHI n hn Λ hΛ
  -- IIF-R gives its cutoff before the Region I center-data premise.
  -- The RR-64-D interface supplies the three pointwise radius estimates on its strip.
  obtain ⟨ηR, hηR, _⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨ηB, hηB, _, _⟩ := h_RIIE1_BD n hn Λ hΛ
  obtain ⟨ηI, hηI, _, hCIN⟩ := h_RIIE1_CIN n hn Λ hΛ
  let η₀ := min ηD (min ηG (min ηP (min ηR (min ηB ηI))))
  have hη₀ : 0 < η₀ := lt_min hηD (lt_min hηG (lt_min hηP (lt_min hηR (lt_min hηB hηI))))
  have hη₀max : η₀ ≤ (2 - α) / 40 := (min_le_left _ _).trans hηDmax
  refine ⟨η₀, hη₀, hη₀max, ?_⟩
  intro η hη θ C_R hCR C_φ hCφ C_γ hCγ C_D₂ _hCD₂ C_BD hCBD
  have hηpos : 0 < η := hη.1
  have hηCIN : η ∈ Ioc 0 ηI := by
    have hcut := hη.2
    simp only [η₀, le_min_iff] at hcut
    exact ⟨hηpos, hcut.2.2.2.2.2⟩
  have hηone : η ≤ 1 := by
    have hα : 2 - α < 1 := (b0Par_two_sub_alpha n hn).2.2
    linarith only [hη.2, hη₀max, hα]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθη : 2 * θ ≤ η := by
    have hθeq : θ * (40 * (n : ℝ)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hθeq, hθ, mul_nonneg hθ.le (sub_nonneg.mpr hnR)]
  have hQexp : 1 - α - η ≤ (c^2 - 1) / 2 - 2 * θ := by
    have hc : 7 / 8 ≤ c^2 := (b0Par_c_sq_mem n hn).1.1
    change 1 - c^2 * (c^2 + 1) - η ≤ _
    nlinarith only [hc, sq_nonneg (c^2 - 7 / 8), hθη]
  obtain ⟨Ubg, hUbg, hUbgOne, _⟩ := RiiEps.riiE1BGREG n hn Λ hΛ
  obtain ⟨Uin, hUin, _, _⟩ := hCIN η hηCIN C_R hCR C_φ hCφ 1 zero_lt_one C_BD hCBD
  let U := min Ubg Uin
  have hU : 0 < U := lt_min hUbg hUin
  have hUone : U ≤ 1 := (min_le_left _ _).trans hUbgOne
  let K_R := C_R * θ⁻¹
  let K_φ := C_φ * θ⁻¹^2
  let C := max (max K_R (max K_φ (K_φ * η⁻¹))) (max C_γ C_BD)
  have hKR : 0 < K_R := by dsimp [K_R]; positivity
  have hKφ : 0 < K_φ := by dsimp [K_φ]; positivity
  have hRC : K_R ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hφUpper : max K_φ (K_φ * η⁻¹) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hφC : K_φ ≤ C := (le_max_left _ _).trans hφUpper
  have hlogC : K_φ * η⁻¹ ≤ C := (le_max_right _ _).trans hφUpper
  have hγC : C_γ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBDC : C_BD ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, hU, hUone, C, hKR.trans_le hRC, ?_⟩
  intro εP1 _hεP1 εP4 _hεP4 ε₅ _hε₅ εRR uIn huIn V₀ _hV₀ Ωb rb φb
    P₀ DB Ω r φ _hBackground _hCenter J f r₀ matchingJets C_bg _hCbg C_in _hCin hBG
    εGeom _hGeom εIn _hIn εSuppliers _hSuppliers ε hε cε S T inv D Ωε rε φε _hSD _hSol
    R Φ scaled γ γε γbar γbarε Dr Drε N Nε ΔuR ΔVuR Q P Δγ γWeight W Δ₂
    hR hφ hγ _hD₂ bondiRows hBD chart Jε fε hER
  have hεpos : 0 < ε := hε.1
  have hεone : ε < 1 := by
    have hεcut : ε < 1 / (200 * (n : ℝ)^2) :=
      hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact hεcut.trans_le ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ((n : ℝ) - 4)]))
  have hce : cε ≠ 0 := mul_ne_zero (sub_pos.mpr hεone).ne' (b0Par_c_pos n hn).ne'
  have hScale {A a b : ℝ} (hAC : A ≤ C) (hA : 0 ≤ A) (hab : a ≤ b) (hb : 0 ≤ b) :
      A * ε * a ≤ C * ε * b :=
    (mul_le_mul_of_nonneg_left hab (mul_nonneg hA hεpos.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hεpos.le) hb)
  refine ⟨?_, ?_, hBG.1, hBG.2.1, hBG.2.2, hER.1, hER.2⟩
  · intro z hz x y
    have ⟨hx, hx1, hy⟩ : 0 < x ∧ x ≤ 1 ∧ 0 < y := by
      obtain ⟨p, ⟨hp, hpV⟩, rfl⟩ := hz
      have hpU : p.1 < 0 := hp.2.1.trans_lt (uEps_neg hεpos)
      have hpVneg : p.2 < 0 :=
        hpV.trans_lt (vCurveEps_neg c Λ ε (uEps ε) hΛ hce (uEps_neg hεpos))
      refine ⟨abs_pos.mpr hpU.ne, ?_, abs_pos.mpr (b0Vchart_neg (n := n) hpVneg).ne⟩
      change |p.1| ≤ 1
      rw [abs_of_neg hpU]
      linarith only [hp.1, huIn.1, hUone]
    have hPow {a b : ℝ} (hab : a ≤ b) : x^b ≤ x^a :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 hab
    obtain ⟨hRadius, hUdiff, hMixed⟩ := hR _ hz
    obtain ⟨hQ, hP⟩ := hφ _ hz
    refine ⟨hRadius.trans (hScale hRC hKR.le (hPow (by linarith)) (by positivity)),
      hUdiff.trans (hScale hRC hKR.le (hPow (by linarith)) (by positivity)),
      hMixed.trans (hScale hRC hKR.le ((hPow (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity)),
      hQ.trans (hScale hφC hKφ.le (hPow hQexp) (by positivity)), ?_,
      (hγ _ hz).trans (hScale hγC hCγ.le le_rfl (by dsimp [γWeight]; positivity))⟩
    have hLog : 1 + Real.log (1 / y) ≤ η⁻¹ * y^(-η) := by
      have h := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hy) hηpos hηone
      rw [one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at h
      simpa only [one_div] using h
    have hVweight : (1 + Real.log (1 / y)) * y^((n : ℝ) - 1) * x^(-(1 / 2 : ℝ)) ≤
        η⁻¹ * (y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) := by
      calc
        _ ≤ (η⁻¹ * y^(-η)) * y^((n : ℝ) - 1) * x^(-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLog (by positivity)) (by positivity)
        _ = _ := by
          rw [show (n : ℝ) - 1 - η = -η + ((n : ℝ) - 1) by ring, Real.rpow_add hy]
          ring
    apply hP.trans
    change K_φ * ε * (x^(c^2 + 1 - 2 * θ) + _) ≤ C * ε * (x^(c^2 + 1 - η) + _)
    rw [mul_add, mul_add]
    refine add_le_add (hScale hφC hKφ.le (hPow (by linarith)) (by positivity)) ?_
    calc
      _ ≤ K_φ * ε * (η⁻¹ * (y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hVweight (mul_nonneg hKφ.le hεpos.le)
      _ = (K_φ * η⁻¹) * ε * (y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) := by ring
      _ ≤ _ := hScale hlogC (by positivity) le_rfl (by positivity)
  · intro p hp
    obtain ⟨hΓ, hBar, hBarDeriv, hScalar, hN, hNDeriv⟩ := hBD p hp
    have hRow {a : ℝ} (ha : 0 ≤ a) : C_BD * a ≤ C * a :=
      mul_le_mul_of_nonneg_right hBDC ha
    have hW : 0 ≤ W p := by dsimp [W]; positivity
    refine ⟨fun i hi => (hΓ i hi).trans (hRow (by positivity)), ?_,
      fun j hj hj₂ => (hBarDeriv j hj hj₂).trans (hRow (by positivity)),
      fun j hj hj₂ => (hScalar j hj hj₂).trans (hRow (by positivity)), ?_,
      hNDeriv.trans (hRow (by positivity))⟩
    · rw [mul_assoc] at hBar ⊢
      exact hBar.trans (hRow (by positivity))
    · rw [mul_assoc] at hN ⊢
      exact hN.trans (hRow (by positivity))

end CriticalCollapse.Cond
