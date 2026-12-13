module

public import CriticalCollapse.Proofs.Rii283.XiRegularity
public import CriticalCollapse.Proofs.Rii283.UniversalBootstrap

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory Filter Topology DoubleNull Riixi300

/-- Graph node RII-XI (RII-MAIN-GAPS §4 L.111–155; arXiv v1 L.1618–1640):
exact normalized lapse equations and both error bounds on every source bootstrap
rectangle. The solution carrier is ℛI ∪ E, as in paper §4 and the approved Section4
energy statement; ξ derivatives use that carrier even when E is a singleton.
Constants are fixed after the curve-data constant and before fields and corner. -/
theorem riiXi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  obtain ⟨UP, hUP, CP, hCP, hPraw⟩ := Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  have hP : ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-UP) 0,
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn → regionIIBootXi c Λ uIn uTilde vTilde ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        CP⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ Ω2 p / partialV D r p ∧
        Ω2 p / partialV D r p ≤ CP * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        CP⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ CP * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        CP⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ CP * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        |r p - -p.1 / 2| ≤ CP * |p.1| ^ (c ^ 2 + 2) ∧ |partialU D r p + 1 / 2| ≤ CP * |p.1| ^ 2 := by
    intro c hc uIn huIn D Ω2 r φ uT vT hT hSub hSol hData hBoot p hp
    have he : regionIIUVRect c Λ uIn uT vT = regionIIBootXi c Λ uIn uT vT :=
      regionIIUVRect_eq_sourceSet c Λ uIn uT vT
    rw [← he] at hSub hBoot hp
    exact hPraw c hc uIn huIn D Ω2 r φ uT vT hT hSub hSol hData hBoot p hp
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let α₀ : ℝ := q * (q + 1)
  let β₀ : ℝ := 2 - α₀
  let K₀ : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hq34 : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀, α₀]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  let U₁ : ℝ := (1 / (4 * CP)) ^ (1 / (q + 1))
  let U₂ : ℝ := (1 / (4 * A)) ^ (1 / β₀)
  let U := min UP (min 1 (min U₁ U₂))
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (by positivity) _
  have hU₂ : 0 < U₂ := Real.rpow_pos_of_pos (by positivity) _
  have hU : 0 < U := lt_min hUP (lt_min one_pos (lt_min hU₁ hU₂))
  let C_rho := max CP (K₀ / 2 + A)
  let C_B1 := max (2 * A) ((|Λ| / 2) * C_rho)
  let C_xi := CP * |Λ| / 2 + 1
  let C_B2 := 2 * A * C_xi + 4 * C_rho * C_xi
  let C_A2 := A * (q + 2)
  let CI := max (max A C_B1) (max (C_A2 + C_B2) (max (|Λ| / 2) 1))
  let U₃ : ℝ := (1 / (2 * K₀)) ^ (1 / (q + 1))
  have hU₃ : 0 < U₃ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min U U₃, lt_min hU hU₃, CI, lt_max_of_lt_left (lt_max_of_lt_left hA), ?_⟩
  intro c hc uIn huInCut Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot
  have huIn : uIn ∈ Ico (-U) 0 := ⟨by linarith [huInCut.1, min_le_left U U₃], huInCut.2⟩
  have hSub : E ⊆ D := subset_union_right
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hK_eq : Riid288.curveK c Λ = K₀ := by unfold Riid288.curveK zC K₀; rw [hc]
  have huInP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith only [huIn.1, min_le_left UP (min 1 (min U₁ U₂))], huIn.2⟩
  have hBounds := hP c hc uIn huInP D Ω2 r φ uTilde vTilde hTilde hSub hSol hData hBoot
  have hu_le1 : ∀ p ∈ E, |p.1| ≤ 1 := by
    intro p hp; rw [abs_of_neg hp.1.2.1]
    linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans (min_le_left 1 (min U₁ U₂))]
  have hdvr_pos : ∀ p ∈ E, 0 < partialV D r p := fun p hp =>
    lt_of_lt_of_le (by positivity : 0 < CP⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))
      (hBounds p hp).2.2.1
  have hr_pos : ∀ p ∈ E, 0 < r p := by
    intro p hp
    have hu_pos : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
    have hU₁_le : |p.1| ≤ U₁ := by
      rw [abs_of_neg hp.1.2.1]
      linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans ((min_le_right 1 _).trans (min_le_left U₁ U₂))]
    have hp1 := Real.rpow_le_rpow (abs_nonneg p.1) hU₁_le (by positivity : 0 ≤ q + 1)
    have heq : U₁ ^ (q + 1) = 1 / (4 * CP) := by
      dsimp [U₁]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : q + 1 ≠ 0), Real.rpow_one]
    have hpow : CP * |p.1| ^ (q + 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (hp1.trans_eq heq) hCP.le).trans_eq (by field_simp [hCP.ne'])
    have hpow2 : CP * |p.1| ^ (c ^ 2 + 2) ≤ (1 / 4) * |p.1| := by
      rw [hc, show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow hu_pos.le
    have h_abs : |p.1| = -p.1 := abs_of_neg hp.1.2.1
    linarith only [(abs_le.mp (hBounds p hp).2.2.2.2.2.2.1).1, hpow2, h_abs, hu_pos]
  have huMap : MapsTo Prod.fst D (Ico uIn 0) := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨hp.1, hp.2.1⟩
    · exact ⟨hp.1.1, hp.1.2.1⟩
  have hcurveMap : MapsTo (fun t => (t, vCurve c Λ t)) (Ico uIn 0) D := by
    intro t ht
    have hx : 0 < |t| := abs_pos.mpr ht.2.ne
    have htU : |t| ≤ U₃ := by
      rw [abs_of_neg ht.2]
      linarith [ht.1, huInCut.1, min_le_right U U₃]
    have he : U₃ ^ (q + 1) = 1 / (2 * K₀) := by
      dsimp [U₃]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : q + 1 ≠ 0), Real.rpow_one]
    have hb : K₀ * |t| ^ (q + 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx.le htU (by positivity)).trans_eq he) hK₀.le).trans_eq
        (by field_simp [hK₀.ne'])
    have hb2 : K₀ * |t| ^ (q + 2) ≤ |t| / 2 := by
      rw [show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one, ← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right hb hx.le]
    have hvc : vCurve c Λ t = -(K₀ * |t| ^ (q + 2)) := by rw [Riid288.vCurve_eq hc0, hK_eq, hc]
    apply Or.inl
    refine ⟨ht.1, ht.2, ?_, le_rfl⟩
    change t ≤ vCurve c Λ t
    rw [hvc]
    rw [abs_of_neg ht.2] at hb2 ⊢
    linarith only [hb2, ht.2]
  have hcv : ∀ t ∈ Ico uIn 0, 0 < partialV D r (t, vCurve c Λ t) := by
    intro t ht
    have htU : |t| ≤ U₂ := by
      rw [abs_of_neg ht.2]
      linarith only [ht.1, huIn.1, (min_le_right UP _).trans ((min_le_right 1 _).trans (min_le_right U₁ U₂))]
    have he : U₂ ^ β₀ = 1 / (4 * A) := by
      dsimp [U₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    have hb : A * |t| ^ β₀ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg t) htU hβ₀.le).trans_eq he) hA.le).trans_eq
        (by field_simp [hA.ne'])
    have hd := (hData (t, vCurve c Λ t)
      (Riid288.mem_curveC_iff_vCurve.mpr ⟨ht, rfl⟩)).2.2.2.2.2.2.1
    have heα : 2 - alphaC c = β₀ := by dsimp [alphaC, β₀, α₀]; rw [hc]
    rw [heα] at hd
    linarith [(abs_le.mp hd).1]
  have hEq := riiXi_exact_equations hcn hΛ hTilde D Ω2 r φ hSub hSol
    huMap hcurveMap hcv hr_pos hdvr_pos
  refine ⟨?_, ?_, riiXi_regularity hcn hΛ hTilde D Ω2 r φ hSub hSol
    huMap hcurveMap hcv hr_pos hdvr_pos⟩
  · intro p hp
    obtain ⟨hγp, hγCp, hξp, hdv, hduF, hdu_logξ, hdu_ξ⟩ := hEq p hp
    have hu_neg : p.1 < 0 := hp.1.2.1
    have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
    have hu1 : |p.1| ≤ 1 := hu_le1 p hp
    let γ := Model2.renormLapse D Ω2 r
    let θ := Model2.renormDvPhi D r φ
    let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
    let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
    let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
    let α := alphaC c
    let I_val := (ξ p - 1) * |p.1| ^ (1 - α) - (c ^ 2 + α) / |p.1| -
      partialU D (fun q => Real.log (ξ q)) p
    have hODE : partialU D ξ p =
        |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I_val) := by
      rw [hdu_ξ]; dsimp [I_val]
      have hpow : |p.1|⁻¹ * |p.1| ^ (2 - α) = |p.1| ^ (1 - α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
      have h1 : |p.1|⁻¹ * |p.1| = 1 := inv_mul_cancel₀ hu_pos.ne'
      calc
        ξ p * partialU D (fun q => Real.log (ξ q)) p
            = ξ p * ((ξ p - 1) * (|p.1|⁻¹ * |p.1| ^ (2 - α)) - (c ^ 2 + α) / |p.1| -
                (|p.1|⁻¹ * |p.1|) * ((ξ p - 1) * |p.1| ^ (1 - α) - (c ^ 2 + α) / |p.1| -
                  partialU D (fun q => Real.log (ξ q)) p)) := by rw [hpow, h1, one_mul]; ring
        _ = _ := by ring
    let k := Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)
    let A_err := k * (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
      (c ^ 2 + α) / |p.1|
    let B_err := (ξ p - 1) * |p.1| ^ (1 - α) - (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1)
    let C_err := ∫ v' in vCurve c Λ p.1..p.2,
      ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') -
        partialU D φ (p.1, v') * partialV D φ (p.1, v'))
    have hI_eq : I_val = A_err + B_err - C_err := by
      dsimp [I_val, A_err, B_err, C_err, k]; rw [hdu_logξ]; ring
    have hpC : (p.1, vCurve c Λ p.1) ∈ curveC c Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1, hp.1.2.1⟩, rfl⟩
    have hDataC := hData (p.1, vCurve c Λ p.1) hpC
    have hA_small : A * |p.1| ^ (2 - q * (q + 1)) ≤ 1 / 4 := by
      have hU₂_le : |p.1| ≤ U₂ := by
        rw [abs_of_neg hu_neg]
        linarith only [hp.1.1, huIn.1, (min_le_right UP _).trans ((min_le_right 1 _).trans (min_le_right U₁ U₂))]
      have hp1 := Real.rpow_le_rpow (abs_nonneg p.1) hU₂_le hβ₀.le
      have heq : U₂ ^ β₀ = 1 / (4 * A) := by
        dsimp [U₂]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (hp1.trans_eq heq) hA.le).trans_eq (by field_simp [hA.ne'])
    have hk_pos : 0 < k := by
      dsimp [k]; exact mul_pos (mul_pos (Riid288.curveK_pos c hΛ) (by positivity)) (Real.rpow_pos_of_pos hu_pos _)
    have hvc_eq_k : vCurve c Λ p.1 = -(K₀ * |p.1| ^ (q + 2)) := by rw [Riid288.vCurve_eq hc0, hK_eq, hc]
    have hq_eq : q = c ^ 2 := hc.symm
    have hk_val : k * (|-(K₀ * |p.1| ^ (q + 2))|)⁻¹ = (q + 2) * |p.1|⁻¹ := by
      rw [← hvc_eq_k]
      have hK_abs : |vCurve c Λ p.1| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
        rw [Riid288.vCurve_eq hc0, abs_neg,
          abs_of_nonneg (mul_nonneg (Riid288.curveK_pos c hΛ).le (Real.rpow_nonneg hu_pos.le _))]
      have hpow : |p.1| ^ (c ^ 2 + 2) = |p.1| ^ (c ^ 2 + 1) * |p.1| := by
        rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
      dsimp [k]; rw [hK_abs, hpow, ← hq_eq]
      field_simp [(Riid288.curveK_pos c hΛ).ne', (Real.rpow_pos_of_pos hu_pos (q + 1)).ne', hu_pos.ne']
    have hk_csq : k * (q / (|-(K₀ * |p.1| ^ (q + 2))|)) = (q + q * (q + 1)) / |p.1| := by
      rw [← hvc_eq_k, hq_eq]
      have h := vCurve_deriv_mul_csq_div hcn hΛ hu_neg
      unfold alphaC at h
      exact h
    have hth_err : |(θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
        q / (|-(K₀ * |p.1| ^ (q + 2))|)| ≤
        A * (|p.1| ^ (2 - q * (q + 1)) * (|-(K₀ * |p.1| ^ (q + 2))|) ^ (-1 : ℝ)) := by
      rw [← hvc_eq_k, hq_eq]
      have h1 := hDataC.2.2.2.1
      change |(θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) -
        c ^ 2 / (|vCurve c Λ p.1|)| ≤ A * (|p.1| ^ (2 - alphaC c) * (|vCurve c Λ p.1|) ^ (-1 : ℝ)) at h1
      simpa only [alphaC] using h1
    have hlog_err : |Real.log (γC p.1 / (4 * |Λ|⁻¹ * |p.1| ^ (-(q * (q + 1)))))| ≤
        A * |p.1| ^ (2 - q * (q + 1)) := by
      have h4p : 0 < 4 * |Λ|⁻¹ * |p.1| ^ (-α) := by positivity
      have h1 : |Real.log (γC p.1 / (4 * |Λ|⁻¹ * |p.1| ^ (-α)))| ≤ A * |p.1| ^ (2 - α) := by
        rw [Real.log_div hγCp.ne' h4p.ne', ← curveC_log_gamma_exact hc0 hΛ hu_neg]
        exact hDataC.2.2.2.2.2.2.2
      simpa only [α, alphaC, ← hq_eq] using h1
    have hr_err : |r p - |p.1| / 2| ≤ CP * |p.1| ^ (q + 2) := by
      have h1 := (hBounds p hp).2.2.2.2.2.2.1; rwa [← abs_of_neg hu_neg, ← hq_eq] at h1
    have hrC_err : |rC p.1 - (-(K₀ * |p.1| ^ (q + 2)) - p.1) / 2| ≤ A * |p.1| ^ (3 : ℕ) := by
      rw [← hvc_eq_k]; exact hDataC.2.2.2.2.1
    have hγ_hi : γ p ≤ CP * (|p.2| ^ q * |p.1| ^ (-q) + |p.1| ^ 2)⁻¹ := by
      have h1 := (hBounds p hp).2.1; rwa [← hq_eq] at h1
    obtain ⟨hA1_raw, hB1_raw, hAB_raw⟩ := riiXi_point_bounds hq34 hq1 hA hCP hK₀ hL hu_neg hu1 hk_pos
      hγp hγCp hA_small hk_val hk_csq hth_err hlog_err hr_err hrC_err hγ_hi
    have hα_c : α = q * (q + 1) := by dsimp [α, alphaC]; rw [← hq_eq]
    have hA1 : |A_err| ≤ A * (|k| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹) := by
      dsimp [A_err]; rw [hα_c, ← hq_eq]; conv_rhs => rw [hvc_eq_k]
      exact hA1_raw
    have hB1 : |B_err| ≤ C_B1 * ((ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α))) := by
      dsimp [B_err, C_B1, C_rho]; rw [hα_c, ← hq_eq]; exact hB1_raw
    have hAB : |A_err| + |B_err| ≤ (C_A2 + C_B2) * |p.1| ^ (1 - α) := by
      dsimp [A_err, B_err, C_A2, C_B2, C_xi, C_rho]; rw [hα_c, ← hq_eq]; exact hAB_raw
    obtain ⟨hC_bound, hC_nonneg⟩ := riiXi_integral_error_bound hcn hΛ hTilde D Ω2 r φ hSub hSol hdvr_pos p hp
    have hA_CI : A ≤ CI := (le_max_left A C_B1).trans (le_max_left _ _)
    have hB1_CI : C_B1 ≤ CI := (le_max_right A C_B1).trans (le_max_left _ _)
    have hAB_CI : C_A2 + C_B2 ≤ CI := (le_max_left (C_A2 + C_B2) _).trans (le_max_right _ _)
    have hC_CI : max (|Λ| / 2) 1 ≤ CI := (le_max_right (C_A2 + C_B2) _).trans (le_max_right _ _)
    have hC_le := hC_bound.trans (mul_le_mul_of_nonneg_right hC_CI hC_nonneg)
    have hA_le := hA1.trans (mul_le_mul_of_nonneg_right hA_CI (by positivity))
    have hB_le := hB1.trans (mul_le_mul_of_nonneg_right hB1_CI
      (mul_nonneg (by linarith only [hξp]) (by positivity)))
    have hAB_le := hAB.trans (mul_le_mul_of_nonneg_right hAB_CI (Real.rpow_nonneg hu_pos.le _))
    refine ⟨hdv, hduF, hdu_logξ, hODE, ?_, ?_⟩
    · change |I_val| ≤ _
      rw [hI_eq]; linarith only [abs_sub (A_err + B_err) C_err, abs_add_le A_err B_err, hA_le, hB_le, hC_le]
    · change |I_val| ≤ _
      rw [hI_eq]; linarith only [abs_sub (A_err + B_err) C_err, abs_add_le A_err B_err, hAB_le, hC_le]
  · intro p hp
    obtain ⟨_, hξd, _, _⟩ := logXi_differentiable hcn hSol huMap hcurveMap hcv (hSub hp) (hdvr_pos p hp)
    have hmaps : MapsTo (fun t : ℝ => (t, p.2)) (Icc uTilde (uCurve c Λ p.2)) E := by
      intro t ht
      have huC_p2_neg : uCurve c Λ p.2 < 0 := xi_uCurve_neg_of_neg hcn hΛ hp.1.2.2.2
      have ht_neg : t < 0 := lt_of_le_of_lt ht.2 huC_p2_neg
      have hvc_le : -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |t| ^ (1 + alphaC c / c ^ 2)) ≤ p.2 := by
        change vCurve c Λ t ≤ p.2
        exact (xi_vCurve_le_iff_le_uCurve hcn hΛ ht_neg hp.1.2.2.2).2 ht.2
      have huC_le : uCurve c Λ p.2 ≤ uCurve c Λ vTilde :=
        (xi_vCurve_le_iff_le_uCurve hcn hΛ huC_p2_neg hTilde.2.2.2).1
          (by rw [Riid288.vCurve_uCurve hc0 hΛ hp.1.2.2.2]; exact hp.2.2.2)
      exact ⟨⟨le_trans hTilde.1 ht.1, ht_neg, hvc_le, hp.1.2.2.2⟩, ht.1, le_trans ht.2 huC_le, hp.2.2.2⟩
    have hline : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), 0) (Icc uTilde (uCurve c Λ p.2)) p.1 :=
      (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
    simpa [partialU, Function.comp_def] using
      hξd.hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hline (fun t ht => hSub (hmaps ht))

end CriticalCollapse.Rii283.Xi
