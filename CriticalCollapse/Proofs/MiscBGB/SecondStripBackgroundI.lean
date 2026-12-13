module

public import CriticalCollapse.Proofs.MiscBGB.SecondStripRegionIRaw
public import CriticalCollapse.Proofs.MiscBGB.SecondStripRegionIWeights
public import CriticalCollapse.Proofs.MiscBGB.SecondStripRegionIExponents
public import CriticalCollapse.Proofs.MiscBGB.SecondStripPowerJets
public import CriticalCollapse.Proofs.MiscBGB.BackgroundSlopeTransfer

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 Gt36

/-- S2-K20 Region I radial denominator from the lower matching width
and the raw outgoing radius control in Prop. 3.1. -/
private theorem regionI_radial_inverse {m K a U t rvRaw rv : ℝ}
    (hm : 0 < m) (hK : 0 < K) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : K * U^(a+2) ≤ t)
    (hRaw : 1/4 ≤ rvRaw) (hEq : rv = m * t^a * rvRaw) :
    0 < rv ∧ |rv⁻¹| ≤ (m/4*K^a)⁻¹ * U^(-3:ℝ) := by
  have ht3 : K^a * U^(3:ℝ) ≤ t^a := by
    have hh := Real.rpow_le_rpow (by positivity) ht ha
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hU.le] at hh
    have hexp : (a+2)*a ≤ 3 := by
      have hh := mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ a+3 by linarith)
      nlinarith only [hh]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hexp) (Real.rpow_nonneg hK.le a)).trans hh
  have hLo : (m/4*K^a) * U^(3:ℝ) ≤ rv := by
    rw [hEq]
    calc
      _ = m * (K^a * U^(3:ℝ)) * (1/4) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht3 hm.le) hRaw (by norm_num)
        (mul_nonneg hm.le (Real.rpow_nonneg ((by positivity : 0 ≤ K*U^(a+2)).trans ht) _))
  have hL : 0 < (m/4*K^a) * U^(3:ℝ) := by positivity
  have hrv := hL.trans_le hLo
  refine ⟨hrv,?_⟩
  rw [abs_of_pos (inv_pos.mpr hrv), Real.rpow_neg hU.le,← mul_inv]
  exact (inv_le_inv₀ hrv hL).2 hLo

/-- S2-K20 Region I mixed radius and gamma bounds from the circular
radius control and the double-null wave equation. -/
private theorem regionI_gamma_wave {Λ a U Y C : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D O r φ) (hp : p ∈ D)
    (hdense : p ∈ closure (interior D)) (hC : 0 < C) (ha : 0 ≤ a)
    (hU : 0 < U) (hU1 : U ≤ 1) (hY : 0 ≤ Y)
    (hr0 : 0 < r p) (hr : r p ≤ U) (hv : 0 < partialV D r p)
    (hO : O p ≤ C * U^a)
    (hGamma : bondiGamma D O r p ≤ C * U^a / (U^(a+2)+Y)) :
    |partialV D (partialU D r) p| ≤ |Λ| * C ∧
      |bondiGamma D O r p| ≤ C * U^(-2:ℝ) := by
  have hO0 := hsol.2.2.2.2.2.1 p hp
  constructor
  · have hComm := DoubleNull.partialU_partialV_comm
      (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp hdense
    have hEq : partialV D (partialU D r) p = Λ/2 * O p * r p := by
      have hw := (hsol.2.2.2.2.2.2 p hp).2.1
      rw [← hComm]
      linarith only [hw]
    have hOC := hO.trans (mul_le_of_le_one_right hC.le (Real.rpow_le_one hU.le hU1 ha))
    have hr1 := hr.trans hU1
    rw [hEq,abs_mul,abs_mul,abs_div,abs_of_pos hO0,abs_of_pos hr0]
    norm_num
    calc
      _ ≤ (|Λ|/2)*C*1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hOC (by positivity)) hr1 hr0.le (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (abs_nonneg Λ) hC.le]
  · rw [abs_of_pos (show 0 < bondiGamma D O r p from div_pos hO0 hv)]
    apply hGamma.trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ U^a/U^(a+2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (le_add_of_nonneg_right hY)
      _ = _ := by rw [← Real.rpow_sub hU]; congr 1 <;> ring

/-- S2-K20 on the Region I side (BDFAM-CLOSE section 2.6 and Prop. 3.1):
the selected background has the sharp slopes on the complete negative
chart, at points in the source width and away from the center. The raw
jets, exact chart conversion, and all Bondi slopes are derived from the
landed background. Both width inequalities restrict the evaluation
point only. -/
theorem bgCommon_regionI_slopes {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) {B : ℝ} (hB : 1 ≤ B) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let φ := bgCommonScalar hn hΛ uIn
      ∀ p ∈ regionK (b0c n^2)
          ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn,
        |p.2| ≤ |p.1|/6 →
        |B0.b0Vchart n p.2| ≤ B*|p.1|^((b0c n^2+2)/(2*(n:ℝ))) →
        let P := B0.toUV n p
        (∀ q : KFamily, |partialV D (q.value D O r φ) P| ≤ C * |p.1|^(-12:ℝ)) ∧
        |partialV D (KFamily.value .radialNull D O r φ) P| ≤ C * |p.1|^(-8:ℝ) := by
  let a := b0c n^2
  let K := (4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)
  have haEq : a = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  obtain ⟨ha,ha1,_⟩ := strip_exponent_margins hn
  rw [← haEq] at ha ha1
  have hK : 0 < K := by
    dsimp [K]
    have := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨C0,hC0,U0,hU0,_,_,H0⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨UI,hUI,hUI1,hUIS,CI,hCI,HI⟩ := bgCommon_regionI_firstStripBounds hn hΛ
  obtain ⟨CJ,hCJ,UJ,hUJ,_,_,HJ⟩ := bgSource_regionI_high_outgoing hn hΛ
  obtain ⟨A,hA,HA⟩ := secondStrip_regionI_raw_weights ha ha1 hK hCJ.le
  let raw := 1 + C0 + A
  have hraw : 0 < raw := by dsimp [raw]; linarith
  let m := 2*(n:ℝ)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < m := by dsimp [m]; linarith
  let J := 5 * m^3 * raw * B^m
  let Q := (m/4 * K^a)⁻¹
  have hJ : 0 < J := by
    dsimp [J]
    have : 0 < B := by linarith
    positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let M := 3 + CI + |Λ| * CI + J + Q
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (abs_nonneg Λ) hCI.le]
  have hM0 : 0 < M := by linarith
  have hM3 : (3:ℝ) ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (abs_nonneg Λ) hCI.le]
  have hMCI : CI ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (abs_nonneg Λ) hCI.le]
  have hMwave : |Λ| * CI ≤ M := by dsimp [M]; linarith
  have hMJ : J ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (abs_nonneg Λ) hCI.le]
  have hMQ : Q ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (abs_nonneg Λ) hCI.le]
  obtain ⟨C,hC,HS⟩ := sharp_family_slopes (Lambda := Λ) hM
  let U := min UI (min U0 (min UJ (u9SourceCutoff hn hΛ)))
  have hU : 0 < U := lt_min hUI (lt_min hU0 (lt_min hUJ (u9SourceCutoff_spec hn hΛ).1))
  have hUI' : U ≤ UI := min_le_left _ _
  have hU0' : U ≤ U0 := (min_le_right _ _).trans (min_le_left _ _)
  have hUJ' : U ≤ UJ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUS' : U ≤ u9SourceCutoff hn hΛ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,hU,hUI'.trans hUI1,hUI'.trans hUIS,C,hC,?_⟩
  intro uIn huIn D O r φ p hp hd hwidth P
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith only [huIn.1,hUI'],huIn.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huI.1,hUIS],huIn.2⟩
  have hb := HI uIn huI p hp hd
  let T := B0.b0D uIn
  let R := regionK a K uIn
  let rr := bgSourceRadius hn hΛ uIn
  let ψ := bgSourceScalar hn hΛ uIn
  have hRT : R ⊆ T := bgSource_regionI_subset hn hΛ uIn
  have hpT : p ∈ T := hRT hp
  have hPD : P ∈ D := ⟨p,hpT,rfl⟩
  have hp0 : p.1 < 0 := hp.2.1
  have ht : 0 < |p.2| := abs_pos.mpr hpT.2.2.ne
  have hs := abs_pos.mpr hp0.ne
  have hs1 : |p.1| ≤ 1 := by rw [abs_of_neg hp0]; linarith only [hp.1,huI.1,hUI1]
  have htlo : K * |p.1|^(a+2) ≤ |p.2| := by
    rw [abs_of_neg hpT.2.2]
    exact le_neg.mp hp.2.2.2
  have hrawSol := (bgSource_solution hn hΛ uIn huS).1 3 (by norm_num)
  have hsol := bgSource_common_chart_solution hn hΛ uIn huS 3 (by norm_num)
  have hR := (u9Source_spec hn hΛ (u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn))
    huIn.2 (hcut.trans hUS')).1 2 le_rfl |>.2.1
  have hdiff : UniqueDiffOn ℝ R := hR
  have eRaw {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f T) :
      EqOn (partialV R f) (partialV T f) R ∧
      EqOn (partialV R (partialV R f)) (partialV T (partialV T f)) R ∧
      EqOn (partialV R (partialV R (partialV R f)))
        (partialV T (partialV T (partialV T f))) R := by
    have step {g h : ℝ × ℝ → ℝ} (he : EqOn g h R) (hc : ContDiffOn ℝ 1 h T) :
        EqOn (partialV R g) (partialV T h) R := by
      intro z hz
      exact (Calc.partialV_congr he hz).trans (Model2.partialV_subset hRT hdiff hz
        (hc.differentiableOn (by norm_num) z (hRT hz)))
    have h₁ : ContDiffOn ℝ 2 (partialV T f) T := Calc.contDiffOn_partialV hrawSol.2.1 hf
    have h₂ : ContDiffOn ℝ 1 (partialV T (partialV T f)) T :=
      Calc.contDiffOn_partialV hrawSol.2.1 h₁
    have e₁ := step (g := f) (h := f) (fun _ _ => rfl) (hf.of_le (by norm_num))
    have e₂ := step e₁ (h₁.of_le (by norm_num))
    exact ⟨e₁,e₂,step e₂ h₂⟩
  have heW (z : ℝ × ℝ) : Eiib299.chartW n z = (z.1,B0.b0vOfV n z.2) := by
    have e : (2*(n:ℝ)) = ((2*n:ℕ):ℝ) := by push_cast; ring
    simp only [Eiib299.chartW,B0.b0vOfV,e,Real.rpow_natCast]
  have hright : ∀ z ∈ D, (Eiib299.chartW n z).2 < 0 ∧ Eiib299.chartW n z ∈ T := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := hz
    have he : Eiib299.chartW n (B0.toUV n q) = q := by
      rw [heW]
      exact Prod.ext rfl ((background_power_chart 3 hn).leftInvOn hq.2.2)
    rw [he]
    exact ⟨hq.2.2,hq⟩
  have hpW : Eiib299.chartW n P = p := by
    rw [heW]
    exact Prod.ext rfl ((background_power_chart 3 hn).leftInvOn hpT.2.2)
  have hneg : ∀ z ∈ D, z.2 < 0 := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := hz
    exact B0.b0Vchart_neg hq.2.2
  have hrr3 : ContDiffOn ℝ 3 rr T := hrawSol.2.2.2.1.of_le (by norm_num)
  have hψ3 : ContDiffOn ℝ 3 ψ T := hrawSol.2.2.2.2.1
  have er := eRaw hrr3
  have eφ := eRaw hψ3
  have hrval : r P = rr p := by
    change rr (P.1,B0.b0vOfV n P.2) = _
    rw [← heW,hpW]
  have hrp : rr p ≤ |p.1| := hrval ▸ hb.2.1
  have hbase := H0 uIn huIn.2 (hcut.trans hU0') p hp
  have hhigh := HJ uIn huIn.2 (hcut.trans hUJ') p hp
  obtain ⟨hrr₂,hrr₃,hφ₂,hφ₃⟩ := HA hs hs1 ht htlo hrp hhigh.1 hhigh.2.1 hhigh.2.2.1 hhigh.2.2.2
  have hRawR : |partialV R rr p| ≤ raw * |p.2|^(1-1:ℝ) := by
    rw [sub_self,Real.rpow_zero,mul_one,abs_of_pos (by linarith only [hbase.1])]
    exact hbase.2.1.trans (by dsimp [raw]; linarith)
  have hRawφ : |partialV R ψ p| ≤ (raw * |p.1|^(-1/2:ℝ)) * |p.2|^(1/2-1:ℝ) := by
    have hh := hbase.2.2.2.2.2.2.2.2.2
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_assoc] at hh
    exact hh.trans (by
      rw [show (1/2-1:ℝ) = -1/2 by norm_num]
      gcongr
      dsimp [raw]; linarith)
  have enhance {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ A*y) : x ≤ raw*y :=
    hx.trans (mul_le_mul_of_nonneg_right (by dsimp [raw]; linarith) hy)
  have Hrc := secondStrip_power_chart_jet_bounds hn hrawSol.2.1 hsol.2.1 hneg
    (fun z hz => (hright z hz).2) hrr3 hPD (b := 1) (A := raw) hraw.le
    (by rw [hpW,← er.1 hp]; exact hRawR)
    (by rw [hpW,← er.2.1 hp,show (1-2:ℝ) = -1 by norm_num]; exact enhance (by positivity) hrr₂)
    (by rw [hpW,← er.2.2 hp,show (1-3:ℝ) = -2 by norm_num]; exact enhance (by positivity) hrr₃)
  have Hφc := secondStrip_power_chart_jet_bounds hn hrawSol.2.1 hsol.2.1 hneg
    (fun z hz => (hright z hz).2) hψ3 hPD (b := 1/2) (A := raw*|p.1|^(-1/2:ℝ))
    (by positivity) (by rw [hpW,← eφ.1 hp]; exact hRawφ)
    (by rw [hpW,← eφ.2.1 hp,show (1/2-2:ℝ) = -3/2 by norm_num, mul_assoc];
        exact enhance (by positivity) hφ₂)
    (by rw [hpW,← eφ.2.2 hp,show (1/2-3:ℝ) = -5/2 by norm_num, mul_assoc];
        exact enhance (by positivity) hφ₃)
  have hEqR : (fun z => rr (Eiib299.chartW n z)) = r := by
    funext z
    rw [heW]
    rfl
  have hEqφ : (fun z => ψ (Eiib299.chartW n z)) = φ := by
    funext z
    rw [heW]
    rfl
  dsimp only at Hrc Hφc
  rw [hEqR] at Hrc
  rw [hEqφ] at Hφc
  simp only [mul_one] at Hrc
  rw [show 2*(n:ℝ)*(1/2) = n by ring] at Hφc
  rw [← mul_assoc (5*m^3) raw] at Hφc
  obtain ⟨hr₁,hr₂,hr₃,hφ₁,hφ₂,hφ₃⟩ := secondStrip_regionI_chart_weights hn
    (A := 5*m^3*raw) (by positivity) hB hs hs1 (by
      change |P.2| ≤ B * |p.1|^((1-1/(2*(n:ℝ))+2)/(2*(n:ℝ)))
      rw [← haEq]
      exact hwidth)
    Hrc.1 Hrc.2.1 Hrc.2.2 Hφc.1 Hφc.2.1 Hφc.2.2
  have hDgeom : D = {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 < 0 ∧
      B0.b0VGamma n z.1 ≤ z.2 ∧ z.2 < 0} := B0.toUV_image_b0D (by omega) uIn
  have hDense : D ⊆ closure (interior D) := by
    rw [hDgeom]
    apply above_graph_in_closure_interior
    unfold B0.b0VGamma B0.b0Vchart
    fun_prop (disch := positivity)
  have hRVeq := (bgCommon_regionI_pullback_partials hn hΛ uIn huS (hcut.trans hUS')
    (hrr3.of_le (by norm_num)) p hp).2
  change partialV D r P = _ at hRVeq
  rw [background_chart_power_weight hn] at hRVeq
  obtain ⟨hRV,hInv⟩ := regionI_radial_inverse hm hK (by linarith only [ha]) ha1
    hs hs1 htlo hbase.1 hRVeq
  obtain ⟨hWave,hGamma⟩ := regionI_gamma_wave hsol hPD (hDense hPD) hCI
    (by linarith only [ha]) hs hs1
    (Real.rpow_nonneg (abs_nonneg P.2) (2*(n:ℝ)-1))
    ((by positivity : 0 < |p.1|/3).trans_le hb.1)
    hb.2.1 hRV hb.2.2.2.2.1 hb.2.2.2.2.2.2.1
  have widen {x k L : ℝ} (hL : L ≤ M) (hx : x ≤ L * |p.1|^k) : x ≤ M*|p.1|^k :=
    hx.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  apply HS D O r φ P |p.1| hsol hDense hPD hs hs1
  · have hh := (inv_le_inv₀ hM0 (by norm_num : (0:ℝ)<3)).2 hM3
    have hR : |p.1| / 3 ≤ r P := hb.1
    rw [div_eq_inv_mul] at hR
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hR
  · exact hb.2.1.trans (le_mul_of_one_le_left hs.le hM)
  · exact hb.2.2.1.trans (by linarith)
  · exact hWave.trans hMwave
  · exact widen hMCI hb.2.2.2.2.2.2.2.1
  · exact widen hMCI hGamma
  · exact widen hMJ hr₁
  · exact widen hMJ hr₂
  · exact widen hMJ hr₃
  · exact widen hMJ hφ₁
  · exact widen hMJ hφ₂
  · exact widen hMJ hφ₃
  · exact widen hMQ hInv
  · exact hRV.ne'

end CriticalCollapse.MiscBGB
