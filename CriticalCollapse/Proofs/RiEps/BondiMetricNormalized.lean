module

public import CriticalCollapse.Proofs.RiEps.BondiNormalizedJets
public import CriticalCollapse.Proofs.RiEps.BondiBarIncomingJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: the radial gamma weights, first-incoming mixed
weights, and the remaining HU rows give the normalized gamma jets. -/
theorem bondi_gamma_normalized {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ 3 g D) {p : ℝ × ℝ} (hp : p ∈ D)
    {B U V X s : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hX : 1 ≤ X)
    (hv : |partialV D g p| ≤ B*X^s/V)
    (hvv : |partialV D (partialV D g) p| ≤ B*X^s/V^2)
    (hvvv : |partialV D (partialV D (partialV D g)) p| ≤ B*X^s/V^3)
    (hu : |partialU D g p| ≤ B*X^s/U)
    (hvu : |partialV D (partialU D g) p| ≤ B*X^s/(U*V))
    (hvvu : |partialV D (partialV D (partialU D g)) p| ≤ B*X^s/(U*V^2))
    (huu : |partialU D (partialU D g) p| ≤ B*X^s/U^2*(1+Real.log X))
    (huuv : |partialU D (partialU D (partialV D g)) p| ≤ B*X^s/(U^2*V)*X)
    (huuu : |partialU D (partialU D (partialU D g)) p| ≤ B*X^s/U^3*X) :
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] g)) p| ≤
        B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  have hx1 : X^s ≤ X^(s+1) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hx2 : X^s*X ≤ X^(s+2) := by
    calc
      _ = X^s*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = X^(s+1) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hx3 : X^s*X ≤ X^(s+3) :=
    hx2.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  have hlog : 1+Real.log X ≤ X := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have swap : EqOn (partialV D (partialU D g)) (partialU D (partialV D g)) D :=
    fun q hq => (partialU_partialV_comm (hg.of_le (by norm_num)) hD hq (hclosure hq)).symm
  have swap2 : partialV D (partialU D (partialU D g)) p =
      partialU D (partialU D (partialV D g)) p := by
    rw [← partialU_partialV_comm (contDiffOn_partialU (n := 2) hg hD) hD hp (hclosure hp),
      partialU_congr swap hp]
  refine bondi_normalized_mixedJets hU hv hvv hvvv ?_ ?_ ?_ ?_ ?_ ?_
  · exact hu.trans (by calc
      _ = B/U*X^s := by ring
      _ ≤ _ := by gcongr)
  · exact hvu.trans (by calc
      _ = B/U*X^s/V := by ring
      _ ≤ _ := by gcongr)
  · exact hvvu.trans (by calc
      _ = B/U*X^s/V^2 := by ring
      _ ≤ _ := by gcongr)
  · exact huu.trans (by calc
      _ ≤ B*X^s/U^2*X := by gcongr
      _ = B/U^2*(X^s*X) := by ring
      _ ≤ _ := by gcongr)
  · rw [swap2]
    exact huuv.trans (by calc
      _ = B/U^2*(X^s*X)/V := by ring
      _ ≤ _ := by gcongr)
  · exact huuu.trans (by calc
      _ = B/U^3*(X^s*X) := by ring
      _ ≤ _ := by gcongr)

/-- RIE-BCU: the radial gammabar weights and the fourth-radius
consequences of HU give every normalized gammabar jet. -/
theorem bondi_bar_normalized {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 4 r D) {p : ℝ × ℝ} (hp : p ∈ D)
    {B U V X s : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1)
    (hV : 0 < V) (hV1 : V ≤ 1) (hX : 1 ≤ X) (hs : 0 ≤ s)
    (hruu : |partialU D (partialU D r) p| ≤ B*U)
    (hruuv : |partialU D (partialU D (partialV D r)) p| ≤ B*X^s)
    (hruuvv : |partialU D (partialU D (partialV D (partialV D r))) p| ≤ B*X^s/V)
    (hruuu : |partialU D (partialU D (partialU D r)) p| ≤ B*(1+Real.log X))
    (hruuuv : |partialU D (partialU D (partialU D (partialV D r))) p| ≤
      B*X^s/U*(1+Real.log X))
    (hruuuu : |partialU D (partialU D (partialU D (partialU D r))) p| ≤
      B/U^3*X^(3/2:ℝ)) :
    let g := fun q => -2*partialU D r q
    |partialV D g p| ≤ (2*B)*X^s/V →
    |partialV D (partialV D g) p| ≤ (2*B)*X^s/V^2 →
    |partialV D (partialV D (partialV D g)) p| ≤ (2*B)*X^s/V^3 →
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] g)) p| ≤
        (2*B)*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  intro g hv hvv hvvv
  obtain ⟨e1,e2,e3⟩ := gammaBar_oneN_jets hD hclosure hr hp
  obtain ⟨e4,e5,e6⟩ := gammaBar_higherIncoming_jets hD hclosure hr hp
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  have hx1 : X^s ≤ X^(s+1) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hx2 : X^s*X ≤ X^(s+2) := by
    calc
      _ = X^s*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = X^(s+1) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hlog : 1+Real.log X ≤ X := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have hUn : 1 ≤ 1/U := (one_le_div hU).2 hU1
  have hVn : 1 ≤ 1/V := (one_le_div hV).2 hV1
  have hUn2 : 1 ≤ 1/U^2 := (one_le_div (by positivity)).2 (by
    simpa using pow_le_pow_left₀ hU.le hU1 2)
  have hp1 : 1 ≤ X^(s+1) := Real.one_le_rpow hX (by positivity)
  have hxp2 : X ≤ X^(s+2) := by
    conv_lhs => rw [← Real.rpow_one X]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hxp3 : X^(3/2:ℝ) ≤ X^(s+3) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  refine bondi_normalized_mixedJets hU hv hvv hvvv ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e1,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*U) := by gcongr
      _ = (2*B)*U := by ring
      _ ≤ 2*B*(1/U)*X^(s+1) := by
        apply le_trans (show (2*B)*U ≤ 2*B by nlinarith only [mul_le_mul_of_nonneg_left hU1 (by positivity : 0 ≤ 2*B)])
        apply le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ 2*B) hUn)
        exact le_mul_of_one_le_right (by positivity) hp1
      _ = _ := by ring
  · rw [e2,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*X^s) := by gcongr
      _ ≤ 2*B*(1/U)*X^(s+1)*(1/V) := by
        apply le_trans (show 2*(B*X^s) ≤ 2*B*X^s by ring_nf; exact le_rfl)
        apply le_trans (show 2*B*X^s ≤ 2*B*X^(s+1) by gcongr)
        apply le_trans (show 2*B*X^(s+1) ≤ 2*B*(1/U)*X^(s+1) by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hUn) (by positivity))
        exact le_mul_of_one_le_right (by positivity) hVn
      _ = _ := by ring
  · rw [e3,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*X^s/V) := by gcongr
      _ = 2*B*X^s*(1/V) := by ring
      _ ≤ 2*B*(1/U)*X^(s+1)*(1/V)*(1/V) := by
        apply le_trans (show 2*B*X^s*(1/V) ≤ 2*B*X^(s+1)*(1/V) by gcongr)
        apply le_trans (show 2*B*X^(s+1)*(1/V) ≤ 2*B*(1/U)*X^(s+1)*(1/V) by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hUn)
              (by positivity)) (by positivity))
        exact le_mul_of_one_le_right (by positivity) hVn
      _ = _ := by ring
  · rw [e4,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*(1+Real.log X)) := by gcongr
      _ ≤ 2*(B*X) := by gcongr
      _ ≤ 2*(B*X^(s+2)) := by gcongr
      _ ≤ (2*B)*X^(s+2)*(1/U^2) := by
        rw [show 2*(B*X^(s+2)) = (2*B)*X^(s+2) by ring]
        exact le_mul_of_one_le_right (by positivity) hUn2
      _ = _ := by ring
  · rw [e5,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B*X^s/U*(1+Real.log X)) := by gcongr
      _ ≤ 2*(B*X^s/U*X) := by gcongr
      _ = (2*B)/U*(X^s*X) := by ring
      _ ≤ (2*B)/U*X^(s+2) := by gcongr
      _ ≤ (2*B)/U*X^(s+2)*(1/U)*(1/V) :=
        (le_mul_of_one_le_right (by positivity) hUn).trans
          (le_mul_of_one_le_right (by positivity) hVn)
      _ = _ := by ring
  · rw [e6,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(B/U^3*X^(3/2:ℝ)) := by gcongr
      _ ≤ 2*(B/U^3*X^(s+3)) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RiEps
