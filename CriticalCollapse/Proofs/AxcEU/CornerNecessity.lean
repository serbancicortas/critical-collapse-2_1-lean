module

public import CriticalCollapse.Proofs.AxcEU.CornerContinuity
public import CriticalCollapse.Proofs.AxcEU.IFBridge

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 8 L.341):
continuity at c of both IF scalar fields forces b Q2(0)=a P1(0).
The proof uses T-Q along y=0, positivity of the square-root kernel,
and arbitrary small quadrants; no scalar mixed derivative is assumed. -/
theorem gtAxcExistence_cornerNecessary {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q)
    (hp : HasCornerValue U.p (e.p₁ 0)) (hq : HasCornerValue Q (e.q₂ 0)) :
    b * e.q₂ 0 = a * e.p₁ 0 := by
  let p₀ := e.p₁ 0
  let q₀ := (a / b) * p₀
  have hc : b * q₀ = a * p₀ := by dsimp [q₀]; field_simp [he.b_pos.ne']
  suffices heq : e.q₂ 0 = q₀ by rw [heq]; exact hc
  by_contra hne
  let D := |e.q₂ 0 - q₀|
  have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hne)
  let γ := slopeGamma a b
  have hγ : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  let E := D / (4 * (1 + 2 * γ))
  have hE : 0 < E := by dsimp [E]; positivity
  have hG : 0 ≤ G := (norm_nonneg U.gr).trans hU.1
  have hE₀ : 0 < E₀ := by linarith [he.bound_one]
  have hm : 0 < min a b := lt_min he.a_pos he.b_pos
  let C := 2 * (|p₀| + |q₀|) * (E₀ + G) / min a b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨δp, hδp, hpδ⟩ := hp E hE
  obtain ⟨δq, hδq, hqδ⟩ := hq E hE
  let θ := min η (min δp (min δq (D / (4 * (C + 1)))))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ht : θ ≤ η := min_le_left _ _
  have hθp : θ ≤ δp := (min_le_right _ _).trans (min_le_left _ _)
  have hθq : θ ≤ δq := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθC : θ ≤ D / (4 * (C + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let V := restrictInput ht U
  let S := restrictField ht Q
  have hV := restrictInput_inBall ht hU
  have hgeoθ : (E₀ + G) * θ ≤ (1 / 50) * min a b :=
    (mul_le_mul_of_nonneg_left ht (by positivity)).trans hgeo
  have hIF := ifSystem_restrict ht h
  let R := reconstructedRadius he hθ (ht.trans hηe) V hV hgeoθ
  let z : Domain θ := ⟨(θ, 0), ⟨⟨hθ.le, le_rfl⟩, ⟨le_rfl, hθ.le⟩⟩,
    fun heq => hθ.ne' (congrArg Prod.fst heq)⟩
  have hpn : ‖V.p - constantField θ p₀‖ ≤ E := by
    apply (BoundedContinuousFunction.norm_le hE.le).mpr
    intro w
    exact (hpδ ⟨w.1, quadrant_mono ht w.2.1, w.2.2⟩
      (w.2.1.1.2.trans hθp) (w.2.1.2.2.trans hθp)).le
  have hqn : |S z - e.q₂ 0| < E :=
    hqδ ⟨z.1, quadrant_mono ht z.2.1, z.2.2⟩ hθq (hθ.le.trans hθq)
  have haff := ifSystem_affine he hθ (ht.trans hηe) V hV hgeoθ S hIF
  have hSz : S z = qField R V.p z := by
    have hh := congrArg (fun F : Field θ => F z) haff.2
    change S z = Real.sqrt (e.r₂ 0 / reconstructedR e V (θ, 0)) * e.q₂ 0 + qField R V.p z at hh
    simpa only [he.r₂_corner, zero_div, Real.sqrt_zero, zero_mul, zero_add] using hh
  have hmis := reconstructed_corner_mismatch he hθ (ht.trans hηe) V hV hgeoθ hc
  have hM : 2 * (|p₀| + |q₀|) * ((E₀ + G) * θ) / min a b = C * θ := by dsimp [C]; ring
  have hM0 : 0 ≤ C * θ := mul_nonneg hC hθ.le
  have hres := horizontal_corner_residual R (p₀ := p₀) (q₀ := q₀) (E := 0) (M := C * θ)
    (by norm_num) hM0 z q₀ (by simp) (by
      intro t htt
      have hh := (hmis (t, 0) ⟨⟨htt.1.le, htt.2.le⟩, ⟨le_rfl, hθ.le⟩⟩).2
      rw [hM] at hh
      exact hh)
  change |q₀ - Real.sqrt (R.r (0, 0) / R.r (θ, 0)) * q₀ -
    qField R (constantField θ p₀) z| ≤ 0 + C * θ at hres
  rw [R.corner, zero_div, Real.sqrt_zero, zero_mul, sub_zero, zero_add] at hres
  have hdiff := qField_norm_le R hγ (le_max_left _ _) (V.p - constantField θ p₀)
  rw [qField_sub] at hdiff
  have hval := (qField R V.p - qField R (constantField θ p₀)).norm_coe_le_norm z
  have hmul := mul_le_mul_of_nonneg_left hpn (by positivity : 0 ≤ 2 * γ)
  have hv : |qField R V.p z - qField R (constantField θ p₀) z| ≤ 2 * γ * E :=
    hval.trans (hdiff.trans hmul)
  have htri : D ≤ E + 2 * γ * E + C * θ := by
    have h1 := abs_sub_le (e.q₂ 0) (S z) q₀
    have h2 := abs_sub_le (S z) (qField R (constantField θ p₀) z) q₀
    rw [abs_sub_comm (e.q₂ 0) (S z)] at h1
    have hv' : |S z - qField R (constantField θ p₀) z| ≤ 2 * γ * E := by
      rw [hSz]
      exact hv
    rw [abs_sub_comm (qField R (constantField θ p₀) z) q₀] at h2
    dsimp only [D]
    linarith
  have hcut := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp hθC
  have hEE : (1 + 2 * γ) * E = D / 4 := by dsimp [E]; field_simp
  nlinarith

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(c)-(d), L.295-L.296,
L.333-L.341): the prescribed scalar corner limits exist if and only if
J1' holds, for every joint IF-solution in the source ball. -/
theorem gtAxcExistence_corner_iff {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    (HasCornerValue U.p (e.p₁ 0) ∧ HasCornerValue Q (e.q₂ 0)) ↔
      b * e.q₂ 0 = a * e.p₁ 0 :=
  ⟨fun hh => gtAxcExistence_cornerNecessary he hη hηe U hU hgeo Q h hh.1 hh.2,
    gtAxcExistence_cornerValues he hη hηe U hU hgeo Q h⟩

end CriticalCollapse.AxcEU
