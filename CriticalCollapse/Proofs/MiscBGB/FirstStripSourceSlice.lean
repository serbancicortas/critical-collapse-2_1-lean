module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripLogGeometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripJacobian

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData Ri211

/-- IIF-R source slice (II-F-CLOSE sections 3.2–3.4):
reflection of the closed characteristic segment uses the literal inverse
background coordinate and preserves both raw first-strip inequalities. -/
theorem firstStrip_reflected_point {n : ℕ} (hn : 4 ≤ n) {vBoundary v x : ℝ}
    (hv : vBoundary ≤ v) (hv0 : v < 0)
    (hx : x ∈ Icc |B0.b0Vchart n v| |B0.b0Vchart n vBoundary|) :
    0 < x ∧ B0.b0vOfV n (-x) ∈ Icc vBoundary v ∧
      B0.b0Vchart n (B0.b0vOfV n (-x)) = -x := by
  have hb0 := hv.trans_lt hv0
  have hw0 := B0.b0Vchart_neg (n := n) hv0
  have hB0 := B0.b0Vchart_neg (n := n) hb0
  have hx0 : 0 < x := (abs_pos.mpr hw0.ne).trans_le hx.1
  have hneg : -x < 0 := neg_neg_of_pos hx0
  have hxChart := B0.b0Vchart_b0vOfV (n := n) (by omega) hneg
  have hlo : B0.b0Vchart n vBoundary ≤ -x := by
    rw [abs_of_neg hB0] at hx
    linarith only [hx.2]
  have hhi : -x ≤ B0.b0Vchart n v := by
    rw [abs_of_neg hw0] at hx
    linarith only [hx.1]
  have hxRaw := B0.b0vOfV_neg (n := n) hneg
  refine ⟨hx0,⟨?_,?_⟩,hxChart⟩
  · exact (B0.b0Vchart_le_iff (by omega) hb0 hxRaw).1 (hxChart ▸ hlo)
  · exact (B0.b0Vchart_le_iff (by omega) hxRaw hv0).1 (hxChart ▸ hhi)

/-- IIF-R source slice powers (II-F-CLOSE section 3.2):
raising the source V width to 2n yields the exact incoming power. -/
theorem firstStrip_width_nat_power {n : ℕ} (hn : 4 ≤ n) {Z u b a : ℝ}
    (hb : 0 ≤ b)
    (hw : b ≤ Z * |u| ^ ((a + 2) / (2 * (n : ℝ)))) :
    b ^ (2 * n) ≤ Z ^ (2 * n) * |u| ^ (a + 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow : (a + 2) / (2 * (n : ℝ)) * (2 * (n : ℝ)) = a + 2 := by
    field_simp
  calc
    _ ≤ (Z * |u| ^ ((a + 2) / (2 * (n : ℝ)))) ^ (2 * n) := pow_le_pow_left₀ hb hw _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg u)]
      push_cast
      rw [hpow]

/-- IIF-R source slice geometry (II-F-CLOSE sections 2.1 and 3):
the literal reflected slice lies in the background chart, has two
positive endpoints, and satisfies both width powers and logarithmic
bounds with constants fixed before the cone, epsilon, or point. -/
theorem firstStrip_actual_slice_geometry {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U E Z H L : ℝ, 0 < U ∧ U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
      0 < E ∧ E ≤ 1 / 16 ∧ 0 < Z ∧ 0 < H ∧ 0 < L ∧
      ∀ eps uIn u v : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
        u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps u ≤ v →
        v ≤ vCurveEps (b0c n) Lambda eps (Elem.uEps eps) →
        let D := B0.toUV n '' B0.b0D uIn
        let w := |B0.b0Vchart n v|
        let b := |B0.b0Vchart n (vCurveEps (b0c n) Lambda eps u)|
        0 < |u| ∧ |u| ≤ 1 ∧ 0 < w ∧ w ≤ b ∧ b ≤ 1 ∧
        b ^ (2 * n) ≤ Z * |u| ^ (b0c n ^ 2 + 2) ∧
        b ≤ Z * |u| ^ ((b0c n ^ 2 + 2) / (2 * (n : ℝ))) ∧
        1 - Real.log b ≤ H * (1 + Real.log (1 / |u|)) ∧
        ∀ x ∈ Icc w b, (u,-x) ∈ D ∧
          eps * (1 + Real.log (1 / |u|) - Real.log x) ≤ L ∧
          0 < partialV D (bgCommonRadius hn hLambda uIn) (u,-x) := by
  have hc := b0Par_c_sq n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨DU,hDU,hDU1,hDUS,DE,hDE,hDE16,HD⟩ := iifBg_firstStrip_radial_positive hn hLambda
  obtain ⟨BU,hBU,_,HB⟩ := epsilon_curve_sixth hn hc hLambda
  obtain ⟨BE,hBE,_,H,hH,HH⟩ := firstStrip_boundary_log hn hc hLambda
  obtain ⟨LE,hLE,_,L,hL,HL⟩ := firstStrip_epsilon_two_log_scale hn hc hLambda
  obtain ⟨W,hW,HW⟩ := firstStrip_uniform_source_width hn hc hLambda
  let U := min DU BU
  let E := min DE (min BE LE)
  let Z := W + W ^ (2 * n)
  have hU : 0 < U := lt_min hDU hBU
  have hE : 0 < E := lt_min hDE (lt_min hBE hLE)
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hDU1
  have hE16 : E ≤ 1/16 := (min_le_left _ _).trans hDE16
  refine ⟨U,E,Z,H,L,hU,hU1,(min_le_left _ _).trans hDUS,hE,hE16,
    by dsimp [Z]; positivity,hH,hL,?_⟩
  intro eps uIn u v he heE huIn hu hvlo hvhi D w b
  have he16 := heE.trans hE16
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have hU0 := abs_pos.mpr hu0.ne
  have hUu : |u| ≤ U := by
    rw [abs_of_neg hu0]
    linarith only [hu.1,huIn.1]
  have hc0 := (b0Par_c_pos n hn).ne'
  have hce : cEps (b0c n) eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hv0 := hvhi.trans_lt
    (vCurveEps_neg (b0c n) Lambda eps _ hLambda hce (Elem.uEps_neg he))
  have hb0 := hvlo.trans_lt hv0
  have hV0 := B0.b0Vchart_neg (n := n) hv0
  have hVB0 := B0.b0Vchart_neg (n := n) hb0
  have hw0 : 0 < w := abs_pos.mpr hV0.ne
  have hwB : w ≤ b := by
    dsimp only [w,b]
    rw [abs_of_neg hV0,abs_of_neg hVB0]
    exact neg_le_neg ((background_power_chart 2 hn).strictMonoOn.monotoneOn hb0 hv0 hvlo)
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hbRaw := HB eps uIn u he he16 (hcut.trans (min_le_right _ _)) hu
  have hb1 : b ≤ 1 := by
    change |-(|vCurveEps (b0c n) Lambda eps u| ^ (1 / (2 * (n : ℝ))))| ≤ 1
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (by linarith only [hbRaw,hUu.trans hU1])
      (by positivity)
  have hWidth := HW eps u _ he he16 hu.2 hb0 le_rfl
  change b ≤ W * _ at hWidth
  have hWZ : W ≤ Z := le_add_of_nonneg_right (by positivity)
  have hPZ : W ^ (2 * n) ≤ Z := le_add_of_nonneg_left hW.le
  have hnat := firstStrip_width_nat_power hn (abs_nonneg _) hWidth
  have hLog := (HH eps u he.le (heE.trans
    ((min_le_right _ _).trans (min_le_left _ _))) hu0 (hUu.trans hU1)).2
  refine ⟨hU0,hUu.trans hU1,hw0,hwB,hb1,hnat.trans
    (mul_le_mul_of_nonneg_right hPZ (by positivity)),hWidth.trans
    (mul_le_mul_of_nonneg_right hWZ (by positivity)),hLog,?_⟩
  intro x hx
  obtain ⟨hx0,hxRaw,hxChart⟩ := firstStrip_reflected_point hn hvlo hv0 hx
  let v' := B0.b0vOfV n (-x)
  have hv' := hxRaw.2.trans hvhi
  have huD : uIn ∈ Ico (-DU) 0 := ⟨by
    have hUD : U ≤ DU := min_le_left _ _
    linarith only [huIn.1,hUD],huIn.2⟩
  obtain ⟨hRaw,hPos⟩ := HD eps uIn he (heE.trans (min_le_left _ _)) huD u v' hu hxRaw.1 hv'
  have hxD : B0.toUV n (u,v') ∈ D := ⟨(u,v'),hRaw,rfl⟩
  change (u,B0.b0Vchart n v') ∈ D at hxD
  rw [hxChart] at hxD hPos
  have hwindow := HL eps u v' he
    (heE.trans ((min_le_right _ _).trans (min_le_right _ _))) hu.2 hv'
  rw [hxChart,abs_neg,abs_of_pos hx0] at hwindow
  exact ⟨hxD,hwindow,hPos⟩

end CriticalCollapse.MiscBGB
