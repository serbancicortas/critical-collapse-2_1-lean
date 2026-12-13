module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseGeometry
public import CriticalCollapse.Proofs.EpsChainB.PowerChartRadialJets
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set FirstStripCorrected EpsChainB

set_option autoImplicit false

/-- A single smaller incoming cutoff absorbs the coefficients in the
relative approximation estimates into the frozen half-exponent loss. -/
theorem firstStrip_approximationCutoff {b K : ℝ} (hb : 0 < b) (hK : 1 ≤ K) :
    ∃ U > 0, U ≤ 1 ∧ ∀ x ∈ Ioc 0 U, ∀ β ≥ b,
      K * x ^ β ≤ x ^ (β / 2) ∧ K * x ^ β ≤ 1 / 2 := by
  let U := ((2 * K)⁻¹ : ℝ) ^ (2 / b)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hbase : 0 < (2 * K)⁻¹ := inv_pos.mpr (by positivity)
  have hbase₁ : (2 * K)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
  have hU₁ : U ≤ 1 := Real.rpow_le_one hbase.le hbase₁ (by positivity)
  refine ⟨U, Real.rpow_pos_of_pos hbase _, hU₁, ?_⟩
  intro x hx β hβ
  have hx₁ := hx.2.trans hU₁
  have hβ₁ : 0 < β := hb.trans_le hβ
  have hU : U ^ (b / 2) = (2 * K)⁻¹ := by
    rw [← Real.rpow_mul hbase.le]
    convert Real.rpow_one ((2 * K)⁻¹ : ℝ) using 2
    field_simp
  have hpow : x ^ (β / 2) ≤ (2 * K)⁻¹ := calc
    _ ≤ x ^ (b / 2) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx₁ (by linarith)
    _ ≤ U ^ (b / 2) := Real.rpow_le_rpow hx.1.le hx.2 (by positivity)
    _ = _ := hU
  have hhalf : K * x ^ (β / 2) ≤ 1 / 2 := by
    calc
      _ ≤ K * (2 * K)⁻¹ := mul_le_mul_of_nonneg_left hpow hKpos.le
      _ = _ := by field_simp
  have hsplit : x ^ β = x ^ (β / 2) * x ^ (β / 2) := by
    rw [← Real.rpow_add hx.1]
    ring_nf
  rw [hsplit, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (hhalf.trans (by norm_num))
  · exact (mul_le_of_le_one_right (mul_nonneg hKpos.le (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_le_one hx.1.le hx₁ (by positivity))).trans hhalf

/-- A small relative error in a positive field can be converted using
the upper bound for the attained field itself. -/
theorem firstStrip_relative_to_absolute {f g t A : ℝ} (hf : 0 < f)
    (ht : t ≤ 1 / 2) (hA : f ≤ A) (h : |f / g - 1| ≤ t) :
    |f - g| ≤ 2 * A * t := by
  have ht₀ := (abs_nonneg _).trans h
  have hratio : 1 / 2 ≤ f / g := by linarith only [(abs_le.mp h).1, ht]
  have hg : 0 < g := by
    by_contra! hneg
    exact (div_nonpos_of_nonneg_of_nonpos hf.le hneg).not_gt
      (lt_of_lt_of_le (by norm_num) hratio)
  have hgA : g ≤ 2 * A := by
    have hh := (le_div_iff₀ hg).mp hratio
    linarith only [hh, hA]
  have heq : f - g = (f / g - 1) * g := by field_simp
  rw [heq, abs_mul, abs_of_pos hg, mul_comm (2*A)]
  exact mul_le_mul h hgA hg.le ht₀

/-- The quotient weights in the power chart give the physical slope
weight after dividing by the outgoing Jacobian. -/
theorem firstStrip_powerSlopeWeight {a m x v : ℝ} (hv : v < 0)
    (hm : 0 < m) (ha : (1 / (2 * m)) * (2 * m - 1) = a) :
    let W := -|v| ^ (1 / (2 * m))
    |W| ^ (2 * m - 1) = |v| ^ a ∧
    (x ^ (a + 2) + |W| ^ (2 * m - 1)) / (2 * m * |v| ^ a) =
      (1 + x ^ (a + 2) * |v| ^ (-a)) / (2 * m) := by
  intro W
  have hvp := abs_pos.mpr hv.ne
  have hW : |W| ^ (2 * m - 1) = |v| ^ a := by
    change |- |v| ^ (1 / (2 * m))| ^ (2 * m - 1) = _
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hvp.le _), ← Real.rpow_mul hvp.le, ha]
  refine ⟨hW, ?_⟩
  rw [hW, Real.rpow_neg hvp.le]
  have hp := Real.rpow_pos_of_pos hvp a
  field_simp
  ring

/-- Within-domain radial derivatives on a subdomain agree with those
on the larger domain wherever the radius slope stays nonzero. -/
theorem firstStrip_radialIterates_subset {D S : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hSD : S ⊆ D) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hrv : ∀ q ∈ D, partialV D r q ≠ 0) (j : ℕ)
    (hr : ContDiffOn ℝ (j+1 : ℕ) r D) (hf : ContDiffOn ℝ j f D) :
    EqOn ((BdBondi.radial S r)^[j] f) ((BdBondi.radial D r)^[j] f) S := by
  induction j generalizing f with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    have hr' : ContDiffOn ℝ (j+1 : ℕ) r D :=
      hr.of_le (by exact_mod_cast (show j+1 ≤ j+1+1 by omega))
    have hrf : ContDiffOn ℝ j (BdBondi.radial D r f) D :=
      (Calc.contDiffOn_partialV hD hf).div (Calc.contDiffOn_partialV hD hr') hrv
    have hfirst : EqOn (BdBondi.radial S r f) (BdBondi.radial D r f) S := by
      intro q hq
      have hrDiff := hr'.differentiableOn (by exact_mod_cast (show j+1 ≠ 0 by omega)) _ (hSD hq)
      have hfDiff := hf.differentiableOn (by exact_mod_cast (show j+1 ≠ 0 by omega)) _ (hSD hq)
      unfold BdBondi.radial
      rw [Model2.partialV_subset hSD hS hq hrDiff, Model2.partialV_subset hSD hS hq hfDiff]
    intro q hq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (physicalRadialJets_congr hfirst j hq).trans (ih hr' hrf hq)

/-- Transfer the pointwise lapse and slope bounds to physical
coordinates with one constant uniform for all perturbed indices. -/
theorem firstStrip_physicalComparisons {N m a lo hi x v γ s : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi) (hx : 0 < x) (hv : v < 0)
    (hm : 0 < m) (hm₁ : 1 ≤ 2 * m) (hmN : m ≤ N)
    (ha : (1 / (2 * m)) * (2 * m - 1) = a) :
    let W := -|v| ^ (1 / (2 * m))
    let w := (x ^ 2 + |W| ^ (2 * m - 1) * x ^ (-a))⁻¹
    let k := x ^ (a + 2) + |W| ^ (2 * m - 1)
    lo * w ≤ γ → γ ≤ hi * w →
    lo * k ≤ (2 * m * |v| ^ a) * s → (2 * m * |v| ^ a) * s ≤ hi * k →
    let w₀ := (|v| ^ a * x ^ (-a) + x ^ 2)⁻¹
    let k₀ := 1 + x ^ (a + 2) * |v| ^ (-a)
    lo * w₀ ≤ γ ∧ γ ≤ hi * w₀ ∧
    (lo / (2 * N)) * k₀ ≤ s ∧ s ≤ hi * k₀ := by
  intro W w k hγlo hγhi hslo hshi w₀ k₀
  obtain ⟨hW, hk⟩ := firstStrip_powerSlopeWeight (x := x) hv hm ha
  have hw : w = w₀ := by
    dsimp only [w, w₀, W]
    rw [hW, add_comm]
  have hK : k / (2 * m * |v| ^ a) = k₀ / (2 * m) := hk
  have hj : 0 < 2 * m * |v| ^ a :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hslo' : lo * (k₀ / (2 * m)) ≤ s := by
    rw [← hK, ← mul_div_assoc]
    exact (div_le_iff₀ hj).mpr (by simpa only [mul_comm s] using hslo)
  have hshi' : s ≤ hi * (k₀ / (2 * m)) := by
    rw [← hK, ← mul_div_assoc]
    exact (le_div_iff₀ hj).mpr (by simpa only [mul_comm s] using hshi)
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀]; positivity
  refine ⟨hw ▸ hγlo, hw ▸ hγhi, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hk₀ (by positivity) (by linarith only [hmN])) hlo.le).trans hslo'
  · exact hshi'.trans (mul_le_mul_of_nonneg_left (div_le_self hk₀ hm₁) hhi.le)

/-- The same physical derivative domain is used for each radial
iterate in the frozen estimates, including on the strip boundaries. -/
theorem firstStrip_physicalBondiTransport {D S : Set (ℝ × ℝ)} {Λ b : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hNeg : ∀ q ∈ S, q.2 < 0) (hSub : S ⊆ D)
    (hs : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hd : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hv : ∀ q ∈ D, 0 < partialV D r q) :
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    ∀ q ∈ S,
      Gt36.bondiGammabar T R (F q) = lapseGammaBar D r q ∧
      partialU T Φ (F q) = partialU D φ q ∧
      (∀ j : ℕ, j ≤ 3 →
        ((BdBondi.radial T R)^[j] Φ) (F q) = ((BdBondi.radial D r)^[j] φ) q) := by
  intro F T w R Φ q hq
  have hV (p : ℝ × ℝ) (hp : p ∈ S) :=
    Model2.partialV_subset hSub hs.2.1 hp
      (hd.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))
  obtain ⟨_,hBar,hU⟩ := solution_bondiFields_powerChart hb hNeg hs q hq
  have hrRestrict := Model2.partialU_subset hSub hs.2.1 hq
    (hd.2.2.2.1.differentiableOn (by norm_num) _ (hSub hq))
  have hφRestrict := Model2.partialU_subset hSub hs.2.1 hq
    (hd.2.2.2.2.1.differentiableOn (by norm_num) _ (hSub hq))
  refine ⟨hBar.trans ?_, hU.trans hφRestrict, ?_⟩
  · exact congrArg (-2 * ·) hrRestrict
  · intro j hj
    exact (solution_scalarRadialJets_powerChart hb hNeg hs
      (fun p hp => hV p hp ▸ hv p (hSub hp)) j hj q hq).trans
      (firstStrip_radialIterates_subset hSub hd.2.1 hs.2.1
        (fun p hp => (hv p hp).ne') j
        (hd.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ 3+1 by omega)))
        (hd.2.2.2.2.1.of_le (by exact_mod_cast hj)) hq)

end CriticalCollapse.Cond
