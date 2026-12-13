module

public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.EXT_C1
import CriticalCollapse.Proofs.Remainder.BootRectangle
import CriticalCollapse.Proofs.Remainder.BootPrinted
import CriticalCollapse.Proofs.Remainder.BootCutoff
import CriticalCollapse.Proofs.Remainder.ExteriorC1Assembly
import CriticalCollapse.Proofs.Model2.Restrict
import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section

namespace CriticalCollapse.FrontierSEG5

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA

set_option autoImplicit false

/-- EXTE-CLOSE §3.2. The terminal coordinate has a cutoff coefficient depending
only on the fixed loss exponent, for the entire positive epsilon range. -/
private theorem terminalCutoff {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    |uEps ε|^η ≤ (η * Real.log 2)⁻¹ * ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := η * Real.log 2 / ε
  have ht : 0 < t := by dsimp [t]; positivity
  have hpow : |uEps ε|^η = Real.exp (-t) := by
    rw [abs_uEps, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [t, div_eq_mul_inv]
    ring
  rw [hpow, Real.exp_neg, show (η * Real.log 2)⁻¹ * ε = t⁻¹ by
    simp only [t, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring]
  exact inv_anti₀ ht ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))

/-- Graph node EXT-BOOT (EXTE-CLOSE §3). Apply the landed pointwise and
energy estimates on the common rectangle. The estimate and cone cutoff
are independent of the chart, raw logarithmic and terminal cutoff coefficients. -/
theorem extBootOnRectangle : Skel.EXT_BOOT := by
  unfold Skel.EXT_BOOT
  intro n hn Λ _hΛ c q α β κ η hη CS hCS CD hCD Cη hCη
  let E := (η * Real.log 2)⁻¹
  have hE : 0 < E := inv_pos.mpr (mul_pos hη.1 (Real.log_pos (by norm_num)))
  obtain ⟨hq, hq1, hgap, hqa⟩ := exterior_boot_source_exponents n hn hη.2
  have hα : α < 2 := by linarith only [hgap, hη.1]
  have hCSpos : 0 < CS := zero_lt_one.trans_le hCS
  obtain ⟨U, hU, hU1, M, hM, hboot⟩ :=
    exterior_boot_rectangle q α η CS E CD Cη Λ
      hq hq1 hη.1 hα hqa hCSpos hE hCD hCη
  obtain ⟨C, hC, hMC, hprinted⟩ :=
    exterior_boot_printed q α η M CS hη.1.le (by linarith only [hq])
      (sub_pos.mpr hgap) hM.le hCSpos.le
  refine ⟨U, hU, hU1, C, hC, ?_⟩
  intro CE _hCE Cω _hCω C_cut _hC_cut A κJ κ₁ uIn₀ huIn₀ V₀ _hV₀ Ω r φ DB D sizeRows hphysical _hcenter hbackground hbgSize
    VSharp VFlat r₀ rIn _hrIn uIn huIn _hrFlat ε hε b old γ χ VEnd V I K Q XL
    hub hb _hcut hwidth _hwidthV₀ hwidthEnd _hEnd hsub hVzero _hVmap _hJac
    D₂ Ω₂ r₂ φ₂ _h₂ _h₂edge XB dev hexterior hextSize Hedge Hlog dV dU dω dR
  have huInU : |uIn| ≤ U := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn₀.1, huIn.1]
  have huInOne : -1 ≤ uIn := by linarith only [neg_abs_le uIn, huInU, hU1]
  have hcut : |b|^η ≤ E * ε := terminalCutoff hη.1 hε.1
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, (hε.2.trans_le (min_le_left _ _)).le⟩
  have hQD : Q ⊆ D := fun _ hp => (hsub hp).1
  have hQK : Q ⊆ K := fun _ hp => (hsub hp).2
  have hQDB : Q ⊆ DB := by
    intro p hp
    obtain ⟨hu, hv⟩ := hQD hp
    exact ⟨hu.1, hu.2, (b0Vchart_neg (n := n) hu.2).le.trans hv.1, hv.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hub).prod (uniqueDiffOn_Icc hwidth.1)
  have hbg := Trans.isDoubleNullSolution_of_le
    (Model2.isDoubleNullSolution_mono hbackground hQD hQ) (j := 2) le_rfl (by norm_num)
  have hext := Trans.isDoubleNullSolution_of_le
    (Model2.isDoubleNullSolution_mono hexterior hQK hQ) (j := 2) le_rfl (by norm_num)
  have onU {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQS : Q ⊆ S) (hf : ContDiffOn ℝ 1 f S) :
      EqOn (partialU Q f) (partialU S f) Q :=
    fun p hp => Model2.partialU_subset hQS hQ hp (hf.differentiableOn one_ne_zero p (hQS hp))
  have onV {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQS : Q ⊆ S) (hf : ContDiffOn ℝ 1 f S) :
      EqOn (partialV Q f) (partialV S f) Q :=
    fun p hp => Model2.partialV_subset hQS hQ hp (hf.differentiableOn one_ne_zero p (hQS hp))
  have ruBg := onU hQD (hbackground.2.2.2.1.of_le (by norm_num))
  have ruExt := onU hQK (hexterior.2.2.2.1.of_le (by norm_num))
  have rvBg := onV hQD (hbackground.2.2.2.1.of_le (by norm_num))
  have rvExt := onV hQK (hexterior.2.2.2.1.of_le (by norm_num))
  have fuBg := onU hQD (hbackground.2.2.2.2.1.of_le (by norm_num))
  have fuExt := onU hQK (hexterior.2.2.2.2.1.of_le (by norm_num))
  have fvBg := onV hQD (hbackground.2.2.2.2.1.of_le (by norm_num))
  have fvExt := onV hQK (hexterior.2.2.2.2.1.of_le (by norm_num))
  have logBg := onV hQD ((hbackground.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hbackground.2.2.2.2.2.1 p hp).ne'))
  have logExt := onV hQK ((hexterior.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hexterior.2.2.2.2.2.1 p hp).ne'))
  have hlapse (p : ℝ × ℝ) (hp : p ∈ Q) :
      0 < Ω p ∧ 0 < dev.lapse p ∧ Ω p ≤ CS * |p.1|^q ∧ dev.lapse p ≤ CS * |p.1|^q :=
    ⟨hbg.2.2.2.2.2.1 p hp, hext.2.2.2.2.2.1 p hp,
      (hbgSize p (hQD hp)).2.2.2.2.2.2.2.1,
      (hextSize p (hQK hp)).2.2.2.2.2.2.2.1⟩
  have hsize (p : ℝ × ℝ) (hp : p ∈ Q) :
      Ω p ≤ CS*|p.1|^q ∧ dev.lapse p ≤ CS*|p.1|^q ∧
      |r p| ≤ CS*|p.1| ∧ dev.radius p ≤ CS*|p.1| ∧ |p.1|/CS ≤ r p ∧
      |p.1|/CS ≤ dev.radius p ∧ |partialU Q r p| ≤ CS ∧
      |partialU Q dev.radius p| ≤ CS ∧ |partialV Q r p| ≤ CS*|p.1|^(q+2) ∧
      |partialV Q dev.radius p| ≤ CS*|p.1|^(q+2) ∧ 0 ≤ partialV Q dev.radius p ∧
      |partialU Q φ p| ≤ CS*|p.1|^(-1 : ℝ) ∧
      |partialU Q dev.scalar p| ≤ CS*|p.1|^(-1 : ℝ) ∧
      |partialV Q φ p| ≤ CS*|p.1|^(q+1) ∧ |partialV Q dev.scalar p| ≤ CS*|p.1|^(q+1) ∧
      |partialV Q (fun z => Real.log (Ω z)) p| ≤ CS*|p.1|^(q+1) ∧
      |partialV Q (fun z => Real.log (dev.lapse z)) p| ≤ CS*|p.1|^(q+1) := by
    obtain ⟨hrL, hrH, huL, huH, hvL, hvH, _, _, hfu, hv, _, _⟩ := hbgSize p (hQD hp)
    obtain ⟨heL, heH, heuL, heuH, hevL, hevH, _, _, hefu, hev, _, _⟩ := hextSize p (hQK hp)
    obtain ⟨hf, hlog⟩ := hv 1 (by norm_num)
    obtain ⟨hef, helog⟩ := hev 1 (by norm_num)
    simp only [Function.iterate_one, Nat.cast_one, one_mul, β] at hf hlog hef helog
    have absoluteU {x : ℝ} (hl : CS⁻¹ ≤ -x) (hh : -x ≤ CS) : |x| ≤ CS := by
      rw [abs_of_nonpos (by linarith only [hl, inv_nonneg.mpr hCSpos.le])]
      exact hh
    have hv0 := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hvL
    have hev0 := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hevL
    rw [abs_of_nonneg ((by positivity : 0 ≤ |p.1|/CS).trans hrL)]
    rw [ruBg hp, ruExt hp, rvBg hp, rvExt hp, fuBg hp, fuExt hp, fvBg hp, fvExt hp,
      logBg hp, logExt hp, abs_of_nonneg hv0, abs_of_nonneg hev0]
    exact ⟨(hlapse p hp).2.2.1, (hlapse p hp).2.2.2, hrH, heH, hrL, heL,
      absoluteU huL huH, absoluteU heuL heuH, hvH, hevH, hev0, hfu, hefu, hf, hef, hlog, helog⟩
  have hcorner : dev.radius (b, 0) = r (b, 0) := by
    have hEnd0 : 0 ≤ VEnd := (by linarith only [hwidth.1] : 0 ≤ 2 * VSharp).trans hwidthEnd
    have hp : (b, (0 : ℝ)) ∈ dataR uIn b 0 VEnd := Or.inl ⟨rfl, le_rfl, hEnd0⟩
    calc
      dev.radius (b, 0) = (rectangleDatum b XB XL (b, 0)).1 := dev.data.2.1 hp
      _ = r (b, 0) := by simp [rectangleDatum, XL, hVzero]
  have hzero (u : ℝ) (hu : u ∈ I) :
      |partialU Q dev.scalar (u, 0) - (1-ε)*partialU Q φ (u, 0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |partialU Q dev.radius (u, 0) - partialU Q r (u, 0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (dev.lapse (u, 0)) - Real.log (Ω (u, 0))| ≤ Cη*ε*|u|^(-η) := by
    have hp : (u, (0 : ℝ)) ∈ Q := ⟨hu, le_rfl, hwidth.1.le⟩
    obtain ⟨hg, hf, hrTrace, hfTrace, hΩTrace⟩ := Hedge u hu
    have hrDB := onU hQDB (hphysical.2.2.2.1.of_le (by norm_num)) hp
    have hfDB := onU hQDB (hphysical.2.2.2.2.1.of_le (by norm_num)) hp
    rw [fuExt hp, hfTrace, hfDB, ruExt hp, hrTrace, hrDB, hΩTrace]
    refine ⟨hf, ?_, (Hlog u hu).1.trans (Hlog u hu).2⟩
    simp only [Gt36.bondiGammabar, ← mul_sub, abs_mul] at hg
    norm_num at hg
    linarith only [hg, abs_nonneg (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0))]
  have hpoint (p : ℝ × ℝ) (hp : p ∈ Q) :
      |dV p| ≤ M*ε*|p.1|^(q+1-η) ∧ |dU p| ≤ M*ε*|p.1|^(1-α-η) ∧
      |dω p| ≤ M*ε*|p.1|^(-η) ∧ |dR p| ≤ M*ε*|p.1|^(q+2-η) := by
    have H := hboot hub hb huInU hwidth hε1 hcut hbg hext hsize hcorner hzero p hp
    change |partialV Q dev.scalar p - (1-ε)*partialV Q φ p| ≤ _ ∧
      |partialU Q dev.scalar p - (1-ε)*partialU Q φ p| ≤ _ ∧
      |dω p| ≤ _ ∧ |partialV Q dev.radius p - partialV Q r p| ≤ _ at H
    simpa only [dV, dU, dR, fvExt hp, fvBg hp, fuExt hp, fuBg hp, rvExt hp, rvBg hp] using H
  intro p hp
  obtain ⟨hV, hU', hω, hR⟩ := hpoint p hp
  have widen (s : ℝ) : M*ε*|p.1|^s ≤ C*ε*|p.1|^s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hε.1.le) (by positivity)
  refine ⟨hV.trans (widen _), hU'.trans (widen _), hω.trans (widen _), hR.trans (widen _), ?_⟩
  intro loss hloss
  obtain ⟨hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4⟩ :=
    hprinted hub.le hb huInOne ⟨hwidth.1.le, hwidth.2⟩ hε.1.le hlapse hpoint p hp
  rcases hloss with rfl | rfl
  · exact ⟨hA1, hA2, hA3, hA4⟩
  · exact ⟨hB1, hB2, hB3, hB4⟩

/-- Graph node EXT-C1 (EXTE-CLOSE §3.6), with the inherited exterior size,
boundary and pointwise coefficients supplied on the common rectangle. -/
theorem extC1OnRectangle : Skel.EXT_C1 := by
  unfold Skel.EXT_C1
  intro n hn Λ _hΛ c q α β κ η hη CS hCS CD hCD CBoot hCBoot
  have hq := (b0Par_c_sq_mem n hn).1
  change (7 : ℝ) / 8 ≤ q ∧ q < 1 at hq
  have hη1 : η ∈ Icc (0 : ℝ) 1 := by
    have hα : 2 - α < 1 := (b0Par_two_sub_alpha n hn).2.2
    exact ⟨hη.1.le, by linarith only [hη.2, hα]⟩
  obtain ⟨C, hC, estimate⟩ := extC1_from_source_estimates (Λ := Λ)
    (zero_le_one.trans hCS) hCBoot.le hCD.le
    (by linarith only [hq.1] : -1 ≤ q) hq.2.le hη1
  refine ⟨C, hC, ?_⟩
  intro CE _hCE A κJ κ₁ U_X hUX uIn₀ huIn₀ V₀ _hV₀ Ω r φ DB D hDB hD
    VSharp VFlat r₀ rIn _hrIn uIn huIn _hmatch ε hε b old γ χ VEnd V I K Q XL
    hab hb hW hQsub hVzero D₂ Ω₂ r₂ φ₂ _hD₂ _hI₂ XB dev hK hsize hbd
    dV dU dω dR hpoint loss hloss p hp
  have ha : -1 ≤ uIn := (neg_le_neg hUX.2).trans (huIn₀.1.trans huIn.1)
  have hQD : Q ⊆ D := fun z hz => (hQsub hz).1
  have hQK : Q ⊆ K := fun z hz => (hQsub hz).2
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hDDB : D ⊆ DB := by
    intro z hz
    exact ⟨hz.1.1, hz.1.2,
      (b0Vchart_neg (n := n) hz.1.2).le.trans hz.2.1, hz.2.2⟩
  have restrict {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hQS : Q ⊆ S)
      (hf : DifferentiableOn ℝ f S) :
      EqOn (partialU Q f) (partialU S f) Q ∧ EqOn (partialV Q f) (partialV S f) Q :=
    ⟨fun _ hz => Model2.partialU_subset hQS hQ hz (hf _ (hQS hz)),
      fun _ hz => Model2.partialV_subset hQS hQ hz (hf _ (hQS hz))⟩
  have hr := restrict hQD (hD.2.2.2.1.differentiableOn (by norm_num))
  have hrE := restrict hQK (hK.2.2.2.1.differentiableOn (by norm_num))
  have hφ := restrict hQD (hD.2.2.2.2.1.differentiableOn (by norm_num))
  have hφE := restrict hQK (hK.2.2.2.2.1.differentiableOn (by norm_num))
  have hcorner : dev.radius (b, 0) = r (b, 0) := by
    have hmem : (b, (0 : ℝ)) ∈ Q := ⟨⟨hab.le, le_rfl⟩, le_rfl, hW.1.le⟩
    have hdata : (b, (0 : ℝ)) ∈ dataR uIn b 0 VEnd := Or.inl ⟨rfl, (hQK hmem).2⟩
    calc
      dev.radius (b, 0) = (rectangleDatum b XB XL (b, 0)).1 := dev.data.2.1 hdata
      _ = r (b, 0) := by simp [rectangleDatum, XL, hVzero]
  have htrace (u : ℝ) (hu : u ∈ I) :
      |partialU Q dev.radius (u, 0) - partialU Q r (u, 0)| ≤ CD * ε * |u|^(2 - η) := by
    have hz : (u, (0 : ℝ)) ∈ Q := ⟨hu, le_rfl, hW.1.le⟩
    have hrestrict := Model2.partialU_subset hDDB hD.2.1 (hQD hz)
      (hDB.2.2.2.1.differentiableOn (by norm_num) _ (hDDB (hQD hz)))
    obtain ⟨hγ, hdev⟩ := hbd u hu
    rw [hrE.1 hz, hr.1 hz, hdev, hrestrict]
    unfold Gt36.bondiGammabar at hγ
    rw [show -2 * partialU D₂ r₂ (u, 0) - -2 * partialU DB r (u, 0) =
      -2 * (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0)) by ring,
      abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hγ
    linarith only [hγ, abs_nonneg (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0))]
  have hsizeQ (z : ℝ × ℝ) (hz : z ∈ Q) :
      Ω z ≤ CS * |z.1|^q ∧ dev.lapse z ≤ CS * |z.1|^q ∧ |r z| ≤ CS * |z.1| := by
    obtain ⟨hrLower, hrUpper, _, hΩUpper, _, hΩEUpper⟩ := hsize z hz
    have hNonneg : 0 ≤ r z := (div_nonneg (abs_nonneg _) (zero_le_one.trans hCS)).trans hrLower
    exact ⟨hΩUpper, hΩEUpper, by simpa only [abs_of_nonneg hNonneg] using hrUpper⟩
  have hpointQ (z : ℝ × ℝ) (hz : z ∈ Q) :
      |partialV Q dev.scalar z - (1 - ε) * partialV Q φ z| ≤ CBoot * ε * |z.1|^(q+1-η) ∧
      |partialU Q dev.scalar z - (1 - ε) * partialU Q φ z| ≤ CBoot * ε * |z.1|^(1-α-η) ∧
      |Real.log (dev.lapse z) - Real.log (Ω z)| ≤ CBoot * ε * |z.1|^(-η) ∧
      |partialV Q dev.radius z - partialV Q r z| ≤ CBoot * ε * |z.1|^(q+2-η) := by
    rw [hφE.2 hz, hφ.2 hz, hφE.1 hz, hφ.1 hz, hrE.2 hz, hr.2 hz]
    exact hpoint z hz
  have bounds := estimate uIn b VSharp ε α hab hb ha hW hε.1.le Ω r φ
    dev.lapse dev.radius dev.scalar
    (Model2.isDoubleNullSolution_mono (Trans.isDoubleNullSolution_of_le hD le_rfl (by norm_num)) hQD hQ)
    (Model2.isDoubleNullSolution_mono (Trans.isDoubleNullSolution_of_le hK le_rfl (by norm_num)) hQK hQ)
    hsizeQ hcorner htrace hpointQ p hp
  dsimp only [dU, dV]
  rw [← hrE.1 hp, ← hr.1 hp, ← hφE.1 hp, ← hφ.1 hp, ← hφE.2 hp, ← hφ.2 hp]
  rcases hloss with rfl | rfl
  · exact bounds.1
  · exact bounds.2

/-- Graph node EXT-BOOT (EXTE-CLOSE §3). The revised estimate also
entails the pre-audit interface used by the exterior proposition. -/
theorem extBootLegacy : Skel.EXT_BOOT_legacy := by
  intro n hn Λ hΛ c q α β κ η hη CE hCE CS hCS CD hCD Cω hCω Cη hCη C_cut hC_cut A κJ κ₁
  obtain ⟨U, hU, hU1, C, hC, estimate⟩ :=
    extBootOnRectangle n hn Λ hΛ η hη CS hCS CD hCD Cη hCη
  refine ⟨U, hU, hU1, C, hC, ?_⟩
  intro uIn₀ huIn₀ V₀ hV₀ Ω r φ DB D sizeRows hPhysical hCenter hBackground hSize
    VSharp VFlat r₀ rIn hrIn uIn huIn hrFlat ε hε b old γ χ VEnd V I K Q XL
    hub hb hcut hwidth hwidthV₀ hwidthEnd hEnd hsub hVzero hVmap hJac
    D₂ Ω₂ r₂ φ₂ h₂ h₂edge XB dev _ _
  exact estimate CE hCE Cω hCω C_cut hC_cut uIn₀ huIn₀ V₀ hV₀ Ω r φ
    hPhysical hCenter hBackground hSize rIn hrIn uIn huIn hrFlat ε hε
    hub hb hcut hwidth hwidthV₀ hwidthEnd hEnd hsub hVzero hVmap hJac
    D₂ Ω₂ r₂ φ₂ h₂ h₂edge dev

/-- Graph node EXT-C1 (EXTE-CLOSE §3.6). The revised estimate also
entails the pre-audit interface used by the exterior proposition. -/
theorem extC1Legacy : Skel.EXT_C1_legacy := by
  intro n hn Λ hΛ c q α β κ η hη CE hCE CS hCS CD hCD CBoot hCBoot A κJ κ₁
  obtain ⟨C, hC, estimate⟩ := extC1OnRectangle n hn Λ hΛ η hη CS hCS CD hCD CBoot hCBoot
  refine ⟨C, hC, ?_⟩
  intro U_X hUX uIn₀ huIn₀ V₀ hV₀ Ω r φ DB D hDB hD
    VSharp VFlat r₀ rIn hrIn uIn huIn hmatch ε hε b old γ χ VEnd V I K Q XL
    hab hb hW hQsub hVzero D₂ Ω₂ r₂ φ₂ hD₂ hI₂ XB dev _ _
  exact estimate CE hCE U_X hUX uIn₀ huIn₀ V₀ hV₀ Ω r φ hDB hD
    rIn hrIn uIn huIn hmatch ε hε hab hb hW hQsub hVzero D₂ Ω₂ r₂ φ₂ hD₂ hI₂ dev

end CriticalCollapse.FrontierSEG5
