module

public import Mathlib
public import CriticalCollapse.Proofs.Duphia302.MixedBound
public import CriticalCollapse.Proofs.Phias301.PhiAAsymptotic
public import CriticalCollapse.Proofs.Rii283.UniversalScalar
public import CriticalCollapse.Proofs.Rii283.UniformCurveData
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

/-!
# Leading asymptotic of `∂_u φ_a` in `ℛ^II`

Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic`
(`source/amendments/main-2026-12-04.tex`, L.1449, L.1468).

Proves both conclusions of `#du-phi-a-asymptotic` on `ℛ^II = regionII c Λ uIn`:
1. `|∂_v ∂_u φ_a(p)| ≤ C * |p.1|^(-3/2) * |p.2|^(-1/2)`
2. `∃ e, |e| ≤ C * |p.1|^(2 - alphaC c) ∧ ∂_u φ_a(p) = (c / |p.1|) * (1 + e)`

Uses `#Fa-cancellation` (`Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces`),
`#dv-phi-a-asymptotic` (`Phia285.dvPhiAAsymptotic_of_sourceTraces`), and
`#scalar-approx-on-curve-C` (`Rii283.Universal.scalarApproxOnCurveC`).
-/

namespace CriticalCollapse.Duphia302

open Set

/-- Exponent and boundary comparison helper: `HasCurveCData` at `(u, v_𝒞(u))` gives
`|(∂_u φ)(u, v_𝒞(u)) - c / |u|| ≤ (A + √K) * |u|^(1 - α)` and
`|(∂_u φ)(u, v_𝒞(u))| ≤ (1 + A + √K) * |u|⁻¹` for `3/4 ≤ c^2 < 1` and `|u| ≤ 1`. -/
lemma du_phi_curveC_error {c Λ uIn A : ℝ} (hc : c ≠ 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    (hΛ : Λ < 0) (hA : 0 ≤ A) {RI : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn RI A Ω2 r φ)
    {u : ℝ} (hu : u ∈ Ico uIn 0) (hu1 : |u| ≤ 1) :
    let a := vCurve c Λ u
    let K := Riid288.curveK c Λ
    |partialU RI φ (u, a) - (c / |u|)| ≤ (A + Real.sqrt K) * |u| ^ (1 - alphaC c) ∧
    |partialU RI φ (u, a)| ≤ (1 + A + Real.sqrt K) * |u|⁻¹ := by
  intro a K
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hu0 : u < 0 := hu.2
  have huabs : 0 < |u| := abs_pos.mpr hu0.ne
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨hβ_pos, hβ_le1, hβ_le2⟩ := Phias301.two_sub_alphaC_bounds hc1 hc2
  have hmem : (u, a) ∈ curveC c Λ uIn := Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩
  have hdu := (hdata (u, a) hmem).2.1
  dsimp only at hdu
  have hvc : a = -(K * |u| ^ (c ^ 2 + 2)) := Riid288.vCurve_eq hc0 u
  have hx : a / u = K * |u| ^ (c ^ 2 + 1) := by
    have hpow : |u| ^ (c ^ 2 + 2) = |u| ^ (c ^ 2 + 1) * |u| := by
      rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add huabs, Real.rpow_one]
    have huinv : u⁻¹ = (-|u|)⁻¹ := by rw [abs_of_neg hu0]; ring
    calc a / u = -(K * |u| ^ (c ^ 2 + 2)) * u⁻¹ := by rw [hvc, div_eq_mul_inv]
      _ = -(K * (|u| ^ (c ^ 2 + 1) * |u|)) * (-|u|)⁻¹ := by rw [hpow, huinv]
      _ = K * |u| ^ (c ^ 2 + 1) := by field_simp [huabs.ne']
  have hsqrt_eq : Real.sqrt (a / u) = Real.sqrt K * |u| ^ ((c ^ 2 + 1) / 2) := by
    rw [hx, Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (|u| ^ (c ^ 2 + 1)),
      ← Real.rpow_mul (abs_nonneg u)]
    congr 2
    ring
  have hneg_cu : -c / u = c / |u| := by rw [abs_of_neg hu0]; ring
  have hc_abs : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hc2.le).trans_eq Real.sqrt_one
  have hpow1 : |u| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) ≤ |u| ^ (1 - alphaC c) := by
    have hexp : 1 - alphaC c ≤ 1 - alphaC c + alphaC c / (2 * c ^ 2) := by linarith [hβ_le2]
    exact Real.rpow_le_rpow_of_exponent_ge huabs hu1 hexp
  have hpow2 : |u| ^ ((c ^ 2 - 1) / 2) ≤ |u| ^ (1 - alphaC c) := by
    have hexp : 1 - alphaC c ≤ (c ^ 2 - 1) / 2 := by linarith
    exact Real.rpow_le_rpow_of_exponent_ge huabs hu1 hexp
  have hsplit_u : |u|⁻¹ * |u| ^ ((c ^ 2 + 1) / 2) = |u| ^ ((c ^ 2 - 1) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add huabs]
    congr 1
    ring
  have hlead_err : |(-c / u) * (1 - Real.sqrt (a / u)) - (c / |u|)| ≤
      Real.sqrt K * |u| ^ (1 - alphaC c) := by
    have hdiff : (-c / u) * (1 - Real.sqrt (a / u)) - c / |u| =
        -(c * |u|⁻¹ * Real.sqrt (a / u)) := by
      rw [hneg_cu]; ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr huabs),
      abs_of_nonneg (Real.sqrt_nonneg _), hsqrt_eq]
    calc |c| * |u|⁻¹ * (Real.sqrt K * |u| ^ ((c ^ 2 + 1) / 2))
        = |c| * Real.sqrt K * (|u|⁻¹ * |u| ^ ((c ^ 2 + 1) / 2)) := by ring
      _ = |c| * Real.sqrt K * |u| ^ ((c ^ 2 - 1) / 2) := by rw [hsplit_u]
      _ ≤ 1 * Real.sqrt K * |u| ^ (1 - alphaC c) := by gcongr
      _ = Real.sqrt K * |u| ^ (1 - alphaC c) := by ring
  have hbd1 : |partialU RI φ (u, a) - (c / |u|)| ≤ (A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by
    have htri : partialU RI φ (u, a) - c / |u| =
        (partialU RI φ (u, a) - (-c / u) * (1 - Real.sqrt (a / u))) +
          ((-c / u) * (1 - Real.sqrt (a / u)) - c / |u|) := by ring
    rw [htri]
    calc |partialU RI φ (u, a) - (-c / u) * (1 - Real.sqrt (a / u)) +
            ((-c / u) * (1 - Real.sqrt (a / u)) - (c / |u|))|
        ≤ |partialU RI φ (u, a) - (-c / u) * (1 - Real.sqrt (a / u))| +
            |(-c / u) * (1 - Real.sqrt (a / u)) - (c / |u|)| := abs_add_le _ _
      _ ≤ A * |u| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) +
            Real.sqrt K * |u| ^ (1 - alphaC c) := add_le_add hdu hlead_err
      _ ≤ A * |u| ^ (1 - alphaC c) + Real.sqrt K * |u| ^ (1 - alphaC c) := by gcongr
      _ = (A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by ring
  refine ⟨hbd1, ?_⟩
  have hpow_m1 : |u| ^ (1 - alphaC c) ≤ |u|⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge huabs hu1 (by linarith)
  have hcu_bd : |(c / |u|)| ≤ |u|⁻¹ := by
    rw [abs_div, abs_of_pos huabs, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr huabs.le) hc_abs
  calc |partialU RI φ (u, a)|
      = |(partialU RI φ (u, a) - (c / |u|)) + (c / |u|)| := by ring_nf
    _ ≤ |partialU RI φ (u, a) - (c / |u|)| + |(c / |u|)| := abs_add_le _ _
    _ ≤ (A + Real.sqrt K) * |u| ^ (1 - alphaC c) + |u|⁻¹ := add_le_add hbd1 hcu_bd
    _ ≤ (A + Real.sqrt K) * |u|⁻¹ + |u|⁻¹ := by gcongr
    _ = (1 + A + Real.sqrt K) * |u|⁻¹ := by ring

/-- Integration helper: from `|∂_v ∂_u φ_a(u, v')| ≤ C_mix * |u|^(-3/2) * |v'|^(-1/2)` on
`{u} × [v_𝒞(u), v]` and a boundary error `|∂_u φ_a(u, v_𝒞(u)) - c/|u|| ≤ C_bd * |u|^(1-α)`,
deduce `∂_u φ_a(u, v) = (c/|u|) * (1 + e)` with `|e| ≤ C * |u|^(2-α)`. -/
lemma duPhiA_asymptotic_of_mixed_bound_and_boundary {c Λ uIn : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0)
    {C_mix C_bd : ℝ} (hC_mix : 0 ≤ C_mix) (hC_bd : 0 ≤ C_bd)
    {φa : ℝ × ℝ → ℝ} {u v : ℝ} (hp : (u, v) ∈ regionII c Λ uIn) (hu1 : |u| ≤ 1)
    (hftc : partialU (regionII c Λ uIn) φa (u, v) -
        partialU (regionII c Λ uIn) φa (u, vCurve c Λ u) =
      ∫ v' in vCurve c Λ u..v,
        partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v'))
    (hmix : ∀ v' ∈ Icc (vCurve c Λ u) v,
      |partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')| ≤
        C_mix * (|u| ^ (-(3 / 2 : ℝ)) * |v'| ^ (-(1 / 2 : ℝ))))
    (hbd : |partialU (regionII c Λ uIn) φa (u, vCurve c Λ u) - (c / |u|)| ≤
      C_bd * |u| ^ (1 - alphaC c)) :
    ∃ e : ℝ,
      |e| ≤ (2 * (2 * C_mix * Real.sqrt (Riid288.curveK c Λ) + C_bd)) * |u| ^ (2 - alphaC c) ∧
      partialU (regionII c Λ uIn) φa (u, v) = c / |u| * (1 + e) := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hc_ne : c ≠ 0 := by intro hz; rw [hz] at hc0; norm_num at hc0
  have hc_abs_lo : 1 / 2 ≤ |c| := by
    have h1 : (1 / 4 : ℝ) ≤ c ^ 2 := by linarith
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ |c| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg c]
  have hu0 : u < 0 := hp.2.1
  have huabs : 0 < |u| := abs_pos.mpr hu0.ne
  have hv0 : v < 0 := hp.2.2.2
  set a := vCurve c Λ u
  have hab : a ≤ v := hp.2.2.1
  set K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨_, hβ_le1, _⟩ := Phias301.two_sub_alphaC_bounds hc1 hc2
  let M : ℝ := C_mix * |u| ^ (-(3 / 2 : ℝ))
  have hM_nonneg : 0 ≤ M := by positivity
  let g : ℝ → ℝ := fun v' => M * (-v') ^ (-(1 / 2 : ℝ))
  have hg_cont : ContinuousOn g (Icc a v) := by
    intro v' hv'
    have hv'0 : -v' ≠ 0 := by linarith [hv'.2.trans_lt hv0]
    exact continuousWithinAt_const.mul
      ((continuousWithinAt_id.neg).rpow_const (Or.inl hv'0))
  have hf_bound : ∀ v' ∈ Ioc a v,
      ‖partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')‖ ≤ g v' := by
    intro v' hv'
    have hv'0 : v' < 0 := hv'.2.trans_lt hv0
    have hm := hmix v' (Ioc_subset_Icc_self hv')
    rw [abs_of_neg hv'0] at hm
    rw [Real.norm_eq_abs]
    dsimp [g, M]
    exact hm.trans_eq (by ring)
  have hint_norm :
      ‖∫ v' in a..v, partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')‖ ≤
        ∫ v' in a..v, g v' :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hf_bound)
      (hg_cont.intervalIntegrable_of_Icc hab)
  have hint_g : ∫ v' in a..v, g v' = M * ∫ v' in a..v, (-v') ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_const_mul M _
  have ha_abs : |a| = K * |u| ^ (c ^ 2 + 2) := by
    dsimp [a]
    rw [Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
  have hsqrt_a : Real.sqrt |a| = Real.sqrt K * |u| ^ ((c ^ 2 + 2) / 2) := by
    rw [ha_abs, Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (|u| ^ (c ^ 2 + 2)),
      ← Real.rpow_mul (abs_nonneg u)]
    congr 2
    ring
  have hsplit : |u| ^ (-(3 / 2 : ℝ)) * |u| ^ ((c ^ 2 + 2) / 2) = |u| ^ ((c ^ 2 - 1) / 2) := by
    rw [← Real.rpow_add huabs]
    congr 1
    ring
  have hpow_le : |u| ^ ((c ^ 2 - 1) / 2) ≤ |u| ^ (1 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge huabs hu1 (by linarith)
  have hint_le :
      |∫ v' in a..v, partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')| ≤
        (2 * C_mix * Real.sqrt K) * |u| ^ (1 - alphaC c) := by
    have h1 : ∫ v' in a..v, g v' ≤ M * (2 * Real.sqrt |a|) := by
      rw [hint_g]
      exact mul_le_mul_of_nonneg_left (Phias301.integral_neg_rpow_neg_half_le hab hv0) hM_nonneg
    calc |∫ v' in a..v, partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')|
        ≤ ∫ v' in a..v, g v' := by simpa only [Real.norm_eq_abs] using hint_norm
      _ ≤ M * (2 * Real.sqrt |a|) := h1
      _ = 2 * C_mix * Real.sqrt K * (|u| ^ (-(3 / 2 : ℝ)) * |u| ^ ((c ^ 2 + 2) / 2)) := by
          rw [hsqrt_a]; dsimp [M]; ring
      _ = 2 * C_mix * Real.sqrt K * |u| ^ ((c ^ 2 - 1) / 2) := by rw [hsplit]
      _ ≤ 2 * C_mix * Real.sqrt K * |u| ^ (1 - alphaC c) := by gcongr
  have hdu_err : |partialU (regionII c Λ uIn) φa (u, v) - (c / |u|)| ≤
      (2 * C_mix * Real.sqrt K + C_bd) * |u| ^ (1 - alphaC c) := by
    have hsplit_du : partialU (regionII c Λ uIn) φa (u, v) - c / |u| =
        (partialU (regionII c Λ uIn) φa (u, v) - partialU (regionII c Λ uIn) φa (u, a)) +
          (partialU (regionII c Λ uIn) φa (u, a) - c / |u|) := by ring
    rw [hsplit_du, hftc]
    calc |(∫ v' in a..v, partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')) +
            (partialU (regionII c Λ uIn) φa (u, a) - (c / |u|))|
        ≤ |∫ v' in a..v, partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) φa) (u, v')| +
            |partialU (regionII c Λ uIn) φa (u, a) - (c / |u|)| := abs_add_le _ _
      _ ≤ (2 * C_mix * Real.sqrt K) * |u| ^ (1 - alphaC c) + C_bd * |u| ^ (1 - alphaC c) :=
            add_le_add hint_le hbd
      _ = (2 * C_mix * Real.sqrt K + C_bd) * |u| ^ (1 - alphaC c) := by ring
  let e := (partialU (regionII c Λ uIn) φa (u, v) - c / |u|) / (c / |u|)
  have hcu_ne : c / |u| ≠ 0 := div_ne_zero hc_ne huabs.ne'
  refine ⟨e, ?_, ?_⟩
  · have he_eq : |e| = (|u| / |c|) * |partialU (regionII c Λ uIn) φa (u, v) - (c / |u|)| := by
      dsimp [e]
      rw [abs_div, abs_div, abs_of_pos huabs]
      field_simp [abs_ne_zero.mpr hc_ne, huabs.ne']
    have hc_inv : |c|⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    have hpow_u : |u| * |u| ^ (1 - alphaC c) = |u| ^ (2 - alphaC c) := by
      calc |u| * |u| ^ (1 - alphaC c)
          = |u| ^ (1 : ℝ) * |u| ^ (1 - alphaC c) := by rw [Real.rpow_one]
        _ = |u| ^ (1 + (1 - alphaC c)) := by rw [Real.rpow_add huabs]
        _ = |u| ^ (2 - alphaC c) := by congr 1; ring
    rw [he_eq]
    calc (|u| / |c|) * |partialU (regionII c Λ uIn) φa (u, v) - (c / |u|)|
        ≤ (|u| / |c|) * ((2 * C_mix * Real.sqrt K + C_bd) * |u| ^ (1 - alphaC c)) := by gcongr
      _ = |c|⁻¹ * (2 * C_mix * Real.sqrt K + C_bd) * (|u| * |u| ^ (1 - alphaC c)) := by ring
      _ ≤ 2 * (2 * C_mix * Real.sqrt K + C_bd) * |u| ^ (2 - alphaC c) := by
          rw [hpow_u]
          gcongr
  · dsimp [e]
    field_simp [hcu_ne]
    ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic`
(arXiv v1 L.1508, L.1468; `Rii283.Universal.scalarApproxOnCurveC` consumer shape):
for `n ≥ 4`, `Λ < 0`, and curve-data constant `A > 0`, there exist `U, C > 0`
(depending only on `n, |Λ|, A`) such that for either sign of `c` with `c^2 = (2n-1)/(2n)`,
any `u_in ∈ [-U, 0)`, and any Region I solution `(Ω², r, φ)` with `IsDoubleNullSolution 2` and
`HasCurveCData` on `𝒞`, on `ℛ^II = regionII c Λ uIn` the approximate scalar field `φ_a`
satisfies `|∂_v ∂_u φ_a(p)| ≤ C |p.1|^(-3/2) |p.2|^(-1/2)` and
`∂_u φ_a(p) = (c / |p.1|)(1 + e)` with `|e| ≤ C |p.1|^(2 - α)`. -/
theorem dvPhiALeadingAsymptotic_duPhiAAsymptotic
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ∀ p ∈ R,
          |partialV R (partialU R φa) p| ≤
            C * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) ∧
          ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            partialU R φa p = c / |p.1| * (1 + e) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith only [hnR]
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨U_m, hU_m, C_mix, hC_mix, H_mix⟩ := mixedPartialBound_of_sourceTraces n hn Λ hΛ A hA
  obtain ⟨U_sc, hU_sc, C_sc, hC_sc, H_sc⟩ :=
    Rii283.Universal.scalarApproxOnCurveC n hn Λ hΛ A hA
  obtain ⟨U_ci, hU_ci, H_ci⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let C_bd := C_sc * (1 + A + Real.sqrt K) + (A + Real.sqrt K)
  have hC_bd : 0 < C_bd := by dsimp [C_bd]; positivity
  let C_du := 2 * (2 * C_mix * Real.sqrt K + C_bd)
  have hC_du : 0 < C_du := by dsimp [C_du]; positivity
  let U := min 1 (min U_m (min U_sc U_ci))
  let C := max C_mix C_du
  have hU : 0 < U := lt_min one_pos (lt_min hU_m (lt_min hU_sc hU_ci))
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hC_mix)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hcn uIn huIn Ω2 r φ RI R θC φC φa hsol hdata p hp
  have hc1 : 3 / 4 ≤ c ^ 2 := by rw [hcn]; exact hqlo
  have hc2 : c ^ 2 < 1 := by rw [hcn]; exact hq1
  have hc_ne : c ≠ 0 := by intro hz; rw [hz] at hc1; norm_num at hc1
  have hK_eq : Riid288.curveK c Λ = K := by
    simp only [Riid288.curveK, zC, hcn]; rfl
  have hu_m : uIn ∈ Ico (-U_m) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_left U_m (min U_sc U_ci)], huIn.2⟩
  have hu_sc : uIn ∈ Ico (-U_sc) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_right U_m (min U_sc U_ci), min_le_left U_sc U_ci], huIn.2⟩
  have hu_ci : uIn ∈ Ico (-U_ci) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_m (min U_sc U_ci)),
      min_le_right U_m (min U_sc U_ci), min_le_right U_sc U_ci], huIn.2⟩
  have hcurve := H_ci c hcn uIn hu_ci Ω2 r φ hdata
  obtain ⟨hθ, _⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hc_ne hΛ huIn.2 Ω2 r φ hsol hcurve
  have hmap : MapsTo (fun u : ℝ => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
    intro u hu
    exact (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  have hφ2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    phiC_contDiffOn_two hc_ne RI φ hsol.2.2.2.2.1 hmap
  have htraces : ∀ q ∈ curveC c Λ uIn,
      θC q.2 = Real.sqrt (r (uCurve c Λ q.2, q.2)) *
        partialV RI φ (uCurve c Λ q.2, q.2) / partialV RI r (uCurve c Λ q.2, q.2) ∧
      |partialV RI φ (uCurve c Λ q.2, q.2) - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤
        A * |q.1| ^ (1 - alphaC c) ∧
      |r (uCurve c Λ q.2, q.2) - (q.2 - q.1) / 2| ≤ A * |q.1| ^ 3 ∧
      |partialV RI r (uCurve c Λ q.2, q.2) - 1 / 2| ≤ A * |q.1| ^ (2 - alphaC c) := by
    intro pt hpt
    have hmem := (Riid288.mem_curveC_iff_uCurve (sq_pos_of_ne_zero hc_ne) hΛ huIn.2).1 hpt
    have hpt_eq : (uCurve c Λ pt.2, pt.2) = pt := Prod.ext hmem.2.symm rfl
    obtain ⟨_, _, hf, _, hr, _, hvr, _⟩ := hdata pt hpt
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rwa [hpt_eq]
  have hmix_all := H_mix c hcn uIn hu_m θC φC hθ hφ2
    (fun v => r (uCurve c Λ v, v))
    (fun v => partialV RI r (uCurve c Λ v, v))
    (fun v => partialV RI φ (uCurve c Λ v, v))
    htraces
  refine ⟨(hmix_all p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  rcases p with ⟨u, v⟩
  have hu : u ∈ Ico uIn 0 := ⟨hp.1, hp.2.1⟩
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1, min_le_left 1 (min U_m (min U_sc U_ci))]
  have hftc := phiA_partialU_ftc hc_ne hc2 hΛ huIn.2 θC φC hθ hφ2 hp
  have hmix_seg : ∀ v' ∈ Icc (vCurve c Λ u) v,
      |partialV R (partialU R φa) (u, v')| ≤
        C_mix * (|u| ^ (-(3 / 2 : ℝ)) * |v'| ^ (-(1 / 2 : ℝ))) := by
    intro v' hv'
    exact hmix_all (u, v') ⟨hp.1, hp.2.1, hv'.1, hv'.2.trans_lt hp.2.2.2⟩
  have hsc := H_sc c hcn uIn hu_sc Ω2 r φ hsol hdata
  have hpt_C : (u, vCurve c Λ u) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩
  have hsc_u := (hsc.2 (u, vCurve c Λ u) hpt_C).2
  obtain ⟨hdu_err, hdu_bd⟩ := du_phi_curveC_error hc_ne hc1 hc2 hΛ hA.le hdata hu hu1
  have hbd_u : |partialU R φa (u, vCurve c Λ u) - (c / |u|)| ≤ C_bd * |u| ^ (1 - alphaC c) := by
    have hsplit : partialU R φa (u, vCurve c Λ u) - c / |u| =
        (partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u)) +
          (partialU RI φ (u, vCurve c Λ u) - c / |u|) := by ring
    have hpow_m1 : |u|⁻¹ * |u| ^ (2 - alphaC c) = |u| ^ (1 - alphaC c) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hp.2.1.ne)]
      congr 1; ring
    have hsc_scaled : C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c) ≤
        C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by
      calc C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c)
          ≤ C_sc * ((1 + A + Real.sqrt (Riid288.curveK c Λ)) * |u|⁻¹) * |u| ^ (2 - alphaC c) := by
              gcongr
        _ = C_sc * (1 + A + Real.sqrt K) * (|u|⁻¹ * |u| ^ (2 - alphaC c)) := by
              rw [hK_eq]; ring
        _ = C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by rw [hpow_m1]
    rw [hsplit]
    calc |partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u) +
            (partialU RI φ (u, vCurve c Λ u) - (c / |u|))|
        ≤ |partialU R φa (u, vCurve c Λ u) - partialU RI φ (u, vCurve c Λ u)| +
            |partialU RI φ (u, vCurve c Λ u) - (c / |u|)| := abs_add_le _ _
      _ ≤ C_sc * |partialU RI φ (u, vCurve c Λ u)| * |u| ^ (2 - alphaC c) +
            (A + Real.sqrt (Riid288.curveK c Λ)) * |u| ^ (1 - alphaC c) :=
            add_le_add hsc_u hdu_err
      _ ≤ C_sc * (1 + A + Real.sqrt K) * |u| ^ (1 - alphaC c) +
            (A + Real.sqrt K) * |u| ^ (1 - alphaC c) := by
            rw [hK_eq]
            exact add_le_add hsc_scaled le_rfl
      _ = C_bd * |u| ^ (1 - alphaC c) := by dsimp [C_bd]; ring
  obtain ⟨e, he, hdu_eq⟩ := duPhiA_asymptotic_of_mixed_bound_and_boundary hc1 hc2 hΛ
    hC_mix.le hC_bd.le hp hu1 hftc hmix_seg hbd_u
  rw [hK_eq] at he
  exact ⟨e, he.trans (mul_le_mul_of_nonneg_right (le_max_right C_mix C_du) (by positivity)), hdu_eq⟩

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic`
(arXiv v1 L.1508, L.1468; `C(n, |Λ|)` scope): eliminating the curve-data constant `A` via
`Riid288.mainPropositionRegionII_dataOnCurveC_of_solution` for any Region I solution with
`HasCenterData`. -/
theorem dvPhiALeadingAsymptotic_duPhiAAsymptotic_of_centerData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCenterData RI (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R,
          |partialV R (partialU R φa) p| ≤
            C * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) ∧
          ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            partialU R φa p = c / |p.1| * (1 + e) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith only [hnR]
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  let c₀ := Real.sqrt q
  have hcn₀ : c₀ ^ 2 = q := Real.sq_sqrt hq.le
  have hcnNeg : (-c₀) ^ 2 = q := by simpa only [neg_sq] using hcn₀
  obtain ⟨UP, hUP, AP, hAP, HP⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c₀ (by rwa [hcn₀]) (by rwa [hcn₀])
  obtain ⟨UN, hUN, AN, hAN, HN⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ (-c₀) (by rwa [hcnNeg]) (by rwa [hcnNeg])
  let A := max AP AN
  have hA : 0 < A := lt_max_iff.mpr (Or.inl hAP)
  obtain ⟨U_du, hU_du, C, hC, H_du⟩ := dvPhiALeadingAsymptotic_duPhiAAsymptotic n hn Λ hΛ A hA
  refine ⟨min U_du (min UP UN), lt_min hU_du (lt_min hUP hUN), C, hC, ?_⟩
  intro c hcn uIn huIn Ω2 r φ RI R θC φC φa hsol hctr p hp
  have hu_du : uIn ∈ Ico (-U_du) 0 :=
    ⟨by linarith [huIn.1, min_le_left U_du (min UP UN)], huIn.2⟩
  have hdata : HasCurveCData c Λ uIn RI A Ω2 r φ := by
    have hsign : c = c₀ ∨ c = -c₀ := by
      rcases le_or_gt 0 c with hc | hc
      · left; nlinarith only [hcn, hcn₀, hc, Real.sqrt_nonneg q]
      · right; nlinarith only [hcn, hcn₀, hc, Real.sqrt_nonneg q]
    rcases hsign with rfl | rfl
    · have huP : uIn ∈ Ico (-UP) 0 :=
        ⟨by linarith [huIn.1, min_le_right U_du (min UP UN), min_le_left UP UN], huIn.2⟩
      exact Rii283.hasCurveCData_mono (le_max_left AP AN) (HP uIn huP Ω2 r φ hsol hctr)
    · have huN : uIn ∈ Ico (-UN) 0 :=
        ⟨by linarith [huIn.1, min_le_right U_du (min UP UN), min_le_right UP UN], huIn.2⟩
      exact Rii283.hasCurveCData_mono (le_max_right AP AN) (HN uIn huN Ω2 r φ hsol hctr)
  exact H_du c hcn uIn hu_du Ω2 r φ hsol hdata p hp

end CriticalCollapse.Duphia302
