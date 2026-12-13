module

public import CriticalCollapse.Proofs.AxcLip.Contraction

@[expose] public section

namespace CriticalCollapse.AxcLip

/-- The slope minimum m, CTMAIN-ORDER §B.1 L.222. -/
noncomputable def slopeMin (a b : ℝ) : ℝ := min a b

/-- The slope imbalance gamma, CTMAIN-ORDER §B.1 L.222. -/
noncomputable def slopeGamma (a b : ℝ) : ℝ := max (a / b) (b / a)

/-- The scalar ball radius Pi, CTMAIN-ORDER §B.4 constant order L.286. -/
noncomputable def scalarBound (E₀ γ : ℝ) : ℝ := 3 * (1 + 2 * γ) * E₀

/-- The eliminated scalar bound Pi_Q, CTMAIN-ORDER §B.4 L.286. -/
noncomputable def qBound (E₀ γ PiBound : ℝ) : ℝ := E₀ + 2 * γ * PiBound

/-- The exponential upper bound e_*, CTMAIN-ORDER §B.4 L.286. -/
noncomputable def expBound (E₀ : ℝ) : ℝ := Real.exp (3 * E₀ + 1)

/-- The mixed-source ball radius G, CTMAIN-ORDER §B.4 L.287. -/
noncomputable def sourceBound (a b E₀ L γ PiBound : ℝ) : ℝ :=
  PiBound * qBound E₀ γ PiBound + L * expBound E₀ * (1 + a + b)

/-- The norm weight mu, CTMAIN-ORDER §B.4 L.288. -/
noncomputable def normWeight (E₀ γ PiBound : ℝ) : ℝ :=
  (12 * (qBound E₀ γ PiBound + 2 * γ * PiBound))⁻¹

/-- The scalar Lipschitz coupling C_P, CTMAIN-ORDER §B.4 L.288. -/
noncomputable def transportConstant (E₀ γ PiBound : ℝ) : ℝ :=
  E₀ + 2 * γ * (E₀ + 6 * γ * PiBound) + 6 * γ * qBound E₀ γ PiBound

/-- The admissible side length from CTMAIN-ORDER §B.4 L.289, also used
as eta_L(Pi,G) for arbitrary upper bounds in §B.5 L.347-L.356. L is |Lambda|.
Inverse square roots express exactly the source's powers -1/2. -/
noncomputable def etaL (ηe a b E₀ L PiBound G : ℝ) : ℝ :=
  let m := slopeMin a b
  let γ := slopeGamma a b
  let μ := normWeight E₀ γ PiBound
  let C := transportConstant E₀ γ PiBound
  min ηe (min 1 (min ((1 / 50) * m / (E₀ + G))
    (min (Real.sqrt G)⁻¹ (min (m * μ / (12 * C))
      (min (m / (12 * PiBound * (E₀ + 6 * γ * PiBound)))
        (min (Real.sqrt (6 * L * expBound E₀))⁻¹
          (Real.sqrt (4 * L * expBound E₀ * (1 + a + b)))⁻¹))))))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.1 L.222): gamma is at
least one, without assuming the two corner slopes equal. -/
theorem slopeGamma_one_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ slopeGamma a b := by
  rcases le_total b a with h | h
  · exact (one_le_div hb).2 h |>.trans (le_max_left _ _)
  · exact (one_le_div ha).2 h |>.trans (le_max_right _ _)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.288): the weight
is positive for positive E0 and nonnegative scalar bound and imbalance. -/
theorem normWeight_pos {E₀ γ PiBound : ℝ} (hE : 0 < E₀) (hγ : 0 ≤ γ)
    (hP : 0 ≤ PiBound) : 0 < normWeight E₀ γ PiBound := by
  unfold normWeight qBound
  positivity

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.288): C_P is positive. -/
theorem transportConstant_pos {E₀ γ PiBound : ℝ} (hE : 0 < E₀) (hγ : 0 ≤ γ)
    (hP : 0 ≤ PiBound) : 0 < transportConstant E₀ γ PiBound := by
  unfold transportConstant qBound
  positivity

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.289):
the explicitly ordered smallness threshold is strictly positive. -/
theorem etaL_pos {ηe a b E₀ L PiBound G : ℝ} (hηe : 0 < ηe)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E₀) (hL : 0 < L)
    (hP : 0 < PiBound) (hG : 0 < G) : 0 < etaL ηe a b E₀ L PiBound G := by
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le ha hb)
  have hm : 0 < slopeMin a b := lt_min ha hb
  have hμ := normWeight_pos hE hγ hP.le
  have hC := transportConstant_pos hE hγ hP.le
  unfold etaL
  dsimp only
  simp only [lt_min_iff]
  exact ⟨hηe, by norm_num, by positivity, by positivity, by positivity,
    by positivity, by unfold expBound; positivity, by unfold expBound; positivity⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.328-L.329):
an inverse-square-root cutoff gives the needed squared smallness estimate. -/
theorem square_small_of_inv_sqrt {η C : ℝ} (hη : 0 ≤ η) (hC : 0 < C)
    (h : η ≤ (Real.sqrt C)⁻¹) : η ^ 2 * C ≤ 1 := by
  have hs := Real.sqrt_pos.mpr hC
  have hmul : η * Real.sqrt C ≤ 1 := (le_div_iff₀ hs).1 (by simpa only [one_div] using h)
  calc
    η ^ 2 * C = (η * Real.sqrt C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC.le]
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hη hs.le) hmul 2
    _ = 1 := by norm_num

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 5, L.325-L.329):
all four scalar smallness bounds required by the weighted contraction
follow from the exact source cutoff eta_L. -/
theorem etaL_contraction_coefficients {η ηe a b E₀ L PiBound G : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E₀) (hL : 0 < L)
    (hP : 0 < PiBound) (hη : 0 ≤ η) (hsmall : η ≤ etaL ηe a b E₀ L PiBound G) :
    transportConstant E₀ (slopeGamma a b) PiBound * η / slopeMin a b ≤
        normWeight E₀ (slopeGamma a b) PiBound / 12 ∧
    PiBound * (E₀ + 6 * slopeGamma a b * PiBound) * η / slopeMin a b ≤ 1 / 12 ∧
    (L / 2) * expBound E₀ * η ^ 2 ≤ 1 / 12 ∧
    L * expBound E₀ * (1 + a + b) * η ^ 2 ≤ 1 / 4 := by
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le ha hb)
  have hm : 0 < slopeMin a b := lt_min ha hb
  have hC := transportConstant_pos hE hγ hP.le
  simp only [etaL, le_min_iff] at hsmall
  obtain ⟨_, _, _, _, hCP, hPsmall, hω, hr⟩ := hsmall
  have hCP' := (le_div_iff₀ (mul_pos (by norm_num) hC)).1 hCP
  have hP' := (le_div_iff₀ (by positivity :
    0 < 12 * PiBound * (E₀ + 6 * slopeGamma a b * PiBound))).1 hPsmall
  have hω' := square_small_of_inv_sqrt hη (by unfold expBound; positivity) hω
  have hr' := square_small_of_inv_sqrt hη (by unfold expBound; positivity) hr
  refine ⟨(div_le_iff₀ hm).2 ?_, (div_le_iff₀ hm).2 ?_, ?_, ?_⟩ <;> nlinarith

end CriticalCollapse.AxcLip
