module

public import CriticalCollapse.Proofs.Legendre.ODE
public import CriticalCollapse.Proofs.Abel.SidewaysS
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Basic

/-!
# GT-CT-K: the sideways kernel `K = ½(ρσ)^(−1/2) P(z)` is a Riemann function of EPD(1)

Source: §2.2, GT-CT-K, L.202–218 (definitions L.192–196).
`z = sideZ`, `K = sideK` are the definitions of `Proofs/Abel/SidewaysS.lean`
(L.194–195); `P = legendreP` (GT-CT-P1). For fixed `σ > 0` the region is
of the points `(ρ,s)` with `ρ ≥ σ`, `|s| ≤ ρ − σ` (closed). `C^∞` and the partial derivatives `K_ρ, K_ρρ, K_s, K_ss`
are taken within that region, via `fderivWithin` on `ℝ × ℝ` in the directions
`(1,0)` (`ρ`) and `(0,1)` (`s`).

Proof: on the region `z ≥ 1`, where `P` agrees with its analytic extension `legendrePExt`
(GT-CT-P1); the extension `K̃ = ½(ρσ)^(−1/2)P̃(z)` is smooth on an open neighbourhood, and the
computation of L.209–217 reduces `K̃_ρρ + K̃_ρ/ρ − K̃_ss` to a multiple of the Legendre ODE
expression `lgOde z` of GT-CT-P2, which vanishes for `z ≥ 1` (`lgOde_eq_zero`).
-/

@[expose] public section

namespace CriticalCollapse.LegendreK

open Real Set Filter Topology CriticalCollapse.Abel CriticalCollapse.Legendre
open scoped ContDiff

/-- The closed region of the points `(ρ,s)` with `ρ ≥ σ`, `|s| ≤ ρ − σ` of GT-CT-K,
points written `(ρ, s)`. -/
def sideRegion (σ : ℝ) : Set (ℝ × ℝ) := {p | σ ≤ p.1 ∧ |p.2| ≤ p.1 - σ}

/-- `κ(ρ,σ) := ½(ρσ)^(−1/2)`. -/
noncomputable def sideKappa (ρ σ : ℝ) : ℝ := (1 / 2) * (ρ * σ) ^ (-(1 / 2 : ℝ))

/-! ### Helpers -/

/-- Helper: the extension `K̃(ρ,s) := ½(ρσ)^(−1/2) P̃(z(ρ,σ,s))` with `P̃ = legendrePExt`. -/
noncomputable def sideKExt (σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2) * (q.1 * σ) ^ (-(1 / 2 : ℝ)) * legendrePExt (sideZ q.1 σ q.2)

/-- Helper: the open set `(ρ > 0, z > 2^(−1/2))` on which `K̃` is smooth. -/
def sideOpen (σ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1} ∩ (fun q : ℝ × ℝ => sideZ q.1 σ q.2) ⁻¹' Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))

lemma sideZ_sub_one {ρ σ s : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) :
    sideZ ρ σ s - 1 = ((ρ - σ) ^ 2 - s ^ 2) / (2 * ρ * σ) := by
  unfold sideZ; field_simp; ring

lemma one_le_sideZ {σ : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} (hp : p ∈ sideRegion σ) :
    1 ≤ sideZ p.1 σ p.2 := by
  obtain ⟨h1, h2⟩ := hp
  have hρ : 0 < p.1 := lt_of_lt_of_le hσ h1
  have h := sideZ_sub_one (s := p.2) hρ.ne' hσ.ne'
  have hs : p.2 ^ 2 ≤ (p.1 - σ) ^ 2 := by
    rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have : 0 ≤ ((p.1 - σ) ^ 2 - p.2 ^ 2) / (2 * p.1 * σ) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma sideRegion_subset_open {σ : ℝ} (hσ : 0 < σ) : sideRegion σ ⊆ sideOpen σ := fun _p hp =>
  ⟨lt_of_lt_of_le hσ hp.1, one_le_mem_Ioi (one_le_sideZ hσ hp)⟩

lemma isOpen_sideOpen {σ : ℝ} (hσ : 0 < σ) : IsOpen (sideOpen σ) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const continuous_fst) isOpen_Ioi
  intro q hq
  have hq' : (0 : ℝ) < q.1 := hq
  unfold sideZ
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

lemma convex_sideRegion (σ : ℝ) : Convex ℝ (sideRegion σ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_le] at hx2 hy2
  have hσ : σ = a * σ + b * σ := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [abs_le]; constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx2.1 ha, mul_le_mul_of_nonneg_left hy2.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx2.2 ha, mul_le_mul_of_nonneg_left hy2.2 hb]

lemma uniqueDiffOn_sideRegion (σ : ℝ) : UniqueDiffOn ℝ (sideRegion σ) := by
  refine uniqueDiffOn_convex (convex_sideRegion σ) ⟨(σ + 1, 0), ?_⟩
  have hO : IsOpen {p : ℝ × ℝ | |p.2| < p.1 - σ} :=
    isOpen_lt (continuous_abs.comp continuous_snd) (continuous_fst.sub continuous_const)
  have hsub : {p : ℝ × ℝ | |p.2| < p.1 - σ} ⊆ sideRegion σ := fun p hp => by
    have hp' : |p.2| < p.1 - σ := hp
    exact ⟨by linarith [abs_nonneg p.2], hp'.le⟩
  refine interior_mono hsub ?_
  rw [hO.interior_eq]
  show |(0 : ℝ)| < σ + 1 - σ
  norm_num

lemma sideK_eq_ext {σ : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} (hp : p ∈ sideRegion σ) :
    sideK p.1 σ p.2 = sideKExt σ p := by
  rw [sideK, sideKExt, legendreP_eq_ext (one_le_sideZ hσ hp)]

lemma contDiffAt_sideZ {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : 0 < q.1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => sideZ q.1 σ q.2) q := by
  unfold sideZ
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by positivity)

lemma contDiffAt_sideKExt {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (sideKExt σ) q := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : (0 : ℝ) < q.1 := hq1
  have hm : ContDiffAt ℝ n (fun q : ℝ × ℝ => (q.1 * σ) ^ (-(1 / 2 : ℝ))) q :=
    ContDiffAt.rpow_const_of_ne (by fun_prop) (by positivity)
  have hE : ContDiffAt ℝ n (fun q : ℝ × ℝ => legendrePExt (sideZ q.1 σ q.2)) q :=
    (analyticOnNhd_legendrePExt _ hq2).contDiffAt.comp q (contDiffAt_sideZ hσ hq1')
  exact (contDiffAt_const.mul hm).mul hE

/-- Helper: a directional derivative in the first coordinate is a one-variable derivative. -/
lemma fderiv_apply_one_zero {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ g p (1, 0) = deriv (fun r => g (r, p.2)) p.1 := by
  have h := hg.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact h.deriv.symm

/-- Helper: a directional derivative in the second coordinate is a one-variable derivative. -/
lemma fderiv_apply_zero_one {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ g p (0, 1) = deriv (fun s => g (p.1, s)) p.2 := by
  have h := hg.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact h.deriv.symm

/-! ### One-variable derivatives of `K̃` -/

lemma hasDerivAt_rpow_mul {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (fun r => (r * σ) ^ (-(1 / 2 : ℝ))) (-((r * σ) ^ (-(1 / 2 : ℝ))) / (2 * r)) r := by
  have h := (hasDerivAt_mul_const (x := r) σ).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl (by positivity))
  convert h using 1
  rw [Real.rpow_sub_one (by positivity)]
  field_simp

/-- Helper: `z_ρ = (ρ² − σ² + s²)/(2ρ²σ)` (L.213). -/
noncomputable def sZr (σ r s : ℝ) : ℝ := (r ^ 2 - σ ^ 2 + s ^ 2) / (2 * r ^ 2 * σ)
/-- Helper: `z_ρρ = (σ² − s²)/(σρ³)` (L.213). -/
noncomputable def sZrr (σ r s : ℝ) : ℝ := (σ ^ 2 - s ^ 2) / (σ * r ^ 3)
/-- Helper: `z_s = −s/(ρσ)` (L.214). -/
noncomputable def sZs (σ r s : ℝ) : ℝ := -s / (r * σ)
/-- Helper: `z_ss = −1/(ρσ)` (L.214). -/
noncomputable def sZss (σ r : ℝ) : ℝ := -1 / (r * σ)
/-- Helper: the prefactor `(ρσ)^(−1/2)`. -/
noncomputable def sM (σ r : ℝ) : ℝ := (r * σ) ^ (-(1 / 2 : ℝ))

/-- Helper: explicit `K̃_ρ`. -/
noncomputable def gR (σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2) * (-(sM σ q.1) / (2 * q.1) * legendrePExt (sideZ q.1 σ q.2) +
    sM σ q.1 * (deriv legendrePExt (sideZ q.1 σ q.2) * sZr σ q.1 q.2))
/-- Helper: explicit `K̃_ρρ`. -/
noncomputable def gRR (σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2) * (3 * sM σ q.1 / (4 * q.1 ^ 2) * legendrePExt (sideZ q.1 σ q.2) +
    2 * (-(sM σ q.1) / (2 * q.1)) * (deriv legendrePExt (sideZ q.1 σ q.2) * sZr σ q.1 q.2) +
    sM σ q.1 * (deriv (deriv legendrePExt) (sideZ q.1 σ q.2) * sZr σ q.1 q.2 ^ 2 +
      deriv legendrePExt (sideZ q.1 σ q.2) * sZrr σ q.1 q.2))
/-- Helper: explicit `K̃_s`. -/
noncomputable def gS (σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2) * sM σ q.1 * (deriv legendrePExt (sideZ q.1 σ q.2) * sZs σ q.1 q.2)
/-- Helper: explicit `K̃_ss`. -/
noncomputable def gSS (σ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2) * sM σ q.1 * (deriv (deriv legendrePExt) (sideZ q.1 σ q.2) * sZs σ q.1 q.2 ^ 2 +
    deriv legendrePExt (sideZ q.1 σ q.2) * sZss σ q.1)

lemma hasDerivAt_sideZ_r {σ r s : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (fun r => sideZ r σ s) (sZr σ r s) r := by
  unfold sideZ sZr
  have h := (((hasDerivAt_pow 2 r).add_const (σ ^ 2)).sub_const (s ^ 2)).div
    ((hasDerivAt_id r).const_mul 2 |>.mul_const σ) (by simp only [id]; positivity)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_sZr {σ r s : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (fun r => sZr σ r s) (sZrr σ r s) r := by
  unfold sZr sZrr
  have h := ((((hasDerivAt_pow 2 r).sub_const (σ ^ 2)).add_const (s ^ 2))).div
    ((hasDerivAt_pow 2 r).const_mul 2 |>.mul_const σ) (by positivity)
  refine h.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_sideZ_s {σ r s : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (fun s => sideZ r σ s) (sZs σ r s) s := by
  unfold sideZ sZs
  have h := ((hasDerivAt_pow 2 s).const_sub (r ^ 2 + σ ^ 2)).div_const (2 * r * σ)
  refine h.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_sZs {σ r s : ℝ} :
    HasDerivAt (fun s => sZs σ r s) (sZss σ r) s := by
  unfold sZs sZss
  have h := (hasDerivAt_id s).neg.div_const (r * σ)
  exact h

lemma hasDerivAt_sM {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (fun r => sM σ r) (-(sM σ r) / (2 * r)) r :=
  hasDerivAt_rpow_mul hσ hr

lemma hasDerivAt_E {z : ℝ} (hz : z ∈ Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) :
    HasDerivAt legendrePExt (deriv legendrePExt z) z :=
  (analyticOnNhd_legendrePExt z hz).differentiableAt.hasDerivAt

lemma hasDerivAt_E1 {z : ℝ} (hz : z ∈ Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) :
    HasDerivAt (deriv legendrePExt) (deriv (deriv legendrePExt) z) z :=
  (analyticOnNhd_legendrePExt.deriv z hz).differentiableAt.hasDerivAt

lemma hasDerivAt_sideKExt_r {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    HasDerivAt (fun r => sideKExt σ (r, q.2)) (gR σ q) q.1 := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : (0 : ℝ) < q.1 := hq1
  have hZ := hasDerivAt_sideZ_r (s := q.2) hσ hq1'
  have hEZ := (hasDerivAt_E hq2).comp q.1 hZ
  have h := ((hasDerivAt_sM hσ hq1').const_mul (1 / 2 : ℝ)).mul hEZ
  unfold sideKExt gR
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

lemma hasDerivAt_gR {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    HasDerivAt (fun r => gR σ (r, q.2)) (gRR σ q) q.1 := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : (0 : ℝ) < q.1 := hq1
  have hZ := hasDerivAt_sideZ_r (s := q.2) hσ hq1'
  have hEZ := (hasDerivAt_E hq2).comp q.1 hZ
  have hE1Z := (hasDerivAt_E1 hq2).comp q.1 hZ
  have hM := hasDerivAt_sM hσ hq1'
  have hMr := (hM.neg.div ((hasDerivAt_id q.1).const_mul 2) (by simp only [id]; positivity))
  have hZr := hasDerivAt_sZr (s := q.2) hσ hq1'
  have h := ((hMr.mul hEZ).add (hM.mul (hE1Z.mul hZr))).const_mul (1 / 2 : ℝ)
  unfold gR gRR
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply, id]
  field_simp
  ring

lemma hasDerivAt_sideKExt_s {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    HasDerivAt (fun s => sideKExt σ (q.1, s)) (gS σ q) q.2 := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : (0 : ℝ) < q.1 := hq1
  have hZ := hasDerivAt_sideZ_s (s := q.2) hσ hq1'
  have hEZ := (hasDerivAt_E hq2).comp q.2 hZ
  have h := hEZ.const_mul ((1 / 2 : ℝ) * sM σ q.1)
  unfold sideKExt gS
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_gS {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    HasDerivAt (fun s => gS σ (q.1, s)) (gSS σ q) q.2 := by
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' : (0 : ℝ) < q.1 := hq1
  have hZ := hasDerivAt_sideZ_s (s := q.2) hσ hq1'
  have hE1Z := (hasDerivAt_E1 hq2).comp q.2 hZ
  have h := (hE1Z.mul (hasDerivAt_sZs (σ := σ) (r := q.1) (s := q.2))).const_mul
    ((1 / 2 : ℝ) * sM σ q.1)
  unfold gS gSS
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- The computation of L.215–217: `K̃_ρρ + K̃_ρ/ρ − K̃_ss = −(ρσ)^(−1/2)/(2ρ²) · lgOde z`. -/
lemma gRR_add_sub_eq {σ : ℝ} (hσ : 0 < σ) (q : ℝ × ℝ) (hq : 0 < q.1) :
    gRR σ q + gR σ q / q.1 - gSS σ q = -(sM σ q.1) / (2 * q.1 ^ 2) * lgOde (sideZ q.1 σ q.2) := by
  unfold gRR gR gSS lgOde sZr sZrr sZs sZss sideZ
  field_simp
  ring

/-! ### From the region to the extension -/

lemma differentiableAt_sideKExt {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    DifferentiableAt ℝ (sideKExt σ) q :=
  (contDiffAt_sideKExt (n := 1) hσ hq).differentiableAt one_ne_zero

lemma differentiableAt_fderiv_sideKExt {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ)
    (v : ℝ × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ (sideKExt σ) q v) q := by
  have h2 : ContDiffAt ℝ 2 (sideKExt σ) q := contDiffAt_sideKExt hσ hq
  exact ((h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

lemma fderiv_sideKExt_r {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    fderiv ℝ (sideKExt σ) q (1, 0) = gR σ q := by
  rw [fderiv_apply_one_zero (differentiableAt_sideKExt hσ hq)]
  exact (hasDerivAt_sideKExt_r hσ hq).deriv

lemma fderiv_sideKExt_s {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    fderiv ℝ (sideKExt σ) q (0, 1) = gS σ q := by
  rw [fderiv_apply_zero_one (differentiableAt_sideKExt hσ hq)]
  exact (hasDerivAt_sideKExt_s hσ hq).deriv

lemma eventually_sideOpen_r {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    ∀ᶠ r in 𝓝 q.1, (r, q.2) ∈ sideOpen σ :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isOpen_sideOpen hσ).mem_nhds hq)

lemma eventually_sideOpen_s {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    ∀ᶠ s in 𝓝 q.2, (q.1, s) ∈ sideOpen σ :=
  (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isOpen_sideOpen hσ).mem_nhds hq)

lemma fderiv_fderiv_sideKExt_r {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    fderiv ℝ (fun q => fderiv ℝ (sideKExt σ) q (1, 0)) q (1, 0) = gRR σ q := by
  rw [fderiv_apply_one_zero (differentiableAt_fderiv_sideKExt hσ hq _)]
  have h : (fun r => fderiv ℝ (sideKExt σ) (r, q.2) (1, 0)) =ᶠ[𝓝 q.1] fun r => gR σ (r, q.2) := by
    filter_upwards [eventually_sideOpen_r hσ hq] with r hr
    exact fderiv_sideKExt_r hσ hr
  rw [h.deriv_eq]
  exact (hasDerivAt_gR hσ hq).deriv

lemma fderiv_fderiv_sideKExt_s {σ : ℝ} (hσ : 0 < σ) {q : ℝ × ℝ} (hq : q ∈ sideOpen σ) :
    fderiv ℝ (fun q => fderiv ℝ (sideKExt σ) q (0, 1)) q (0, 1) = gSS σ q := by
  rw [fderiv_apply_zero_one (differentiableAt_fderiv_sideKExt hσ hq _)]
  have h : (fun s => fderiv ℝ (sideKExt σ) (q.1, s) (0, 1)) =ᶠ[𝓝 q.2] fun s => gS σ (q.1, s) := by
    filter_upwards [eventually_sideOpen_s hσ hq] with s hs
    exact fderiv_sideKExt_s hσ hs
  rw [h.deriv_eq]
  exact (hasDerivAt_gS hσ hq).deriv

lemma fderivWithin_sideK {σ : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} (hp : p ∈ sideRegion σ) :
    fderivWithin ℝ (fun q : ℝ × ℝ => sideK q.1 σ q.2) (sideRegion σ) p =
      fderiv ℝ (sideKExt σ) p := by
  rw [fderivWithin_congr (fun q hq => sideK_eq_ext hσ hq) (sideK_eq_ext hσ hp)]
  exact (differentiableAt_sideKExt hσ (sideRegion_subset_open hσ hp)).fderivWithin
    (uniqueDiffOn_sideRegion σ p hp)

lemma fderivWithin_fderivWithin_sideK {σ : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} (hp : p ∈ sideRegion σ)
    (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun q : ℝ × ℝ => sideK q.1 σ q.2) (sideRegion σ) q v)
        (sideRegion σ) p = fderiv ℝ (fun q => fderiv ℝ (sideKExt σ) q v) p := by
  rw [fderivWithin_congr (fun q hq => by rw [fderivWithin_sideK hσ hq])
    (by rw [fderivWithin_sideK hσ hp])]
  exact (differentiableAt_fderiv_sideKExt hσ (sideRegion_subset_open hσ hp) v).fderivWithin
    (uniqueDiffOn_sideRegion σ p hp)

lemma sideZ_char {ρ σ s : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (hs : s ^ 2 = (ρ - σ) ^ 2) :
    sideZ ρ σ s = 1 := by
  unfold sideZ; rw [hs]; field_simp; ring

/-- Graph node GT-CT-K: for fixed `σ > 0`, on the
region of the points `(ρ,s)` with `ρ ≥ σ`, `|s| ≤ ρ − σ`, the sideways kernel `K(ρ,σ,s) = ½(ρσ)^(−1/2)P(z(ρ,σ,s))`,
`z = (ρ² + σ² − s²)/(2ρσ)`, `P = P_(−1/2)`:
(a) is `C^∞` (within the closed region);
(b) satisfies `K_ρρ + K_ρ/ρ − K_ss = 0` at every point of the region (partial derivatives within
the region, directions `(1,0)` for `ρ` and `(0,1)` for `s`);
(c) equals `κ(ρ,σ) = ½(ρσ)^(−1/2)` on the characteristics `s = ±(ρ − σ)`, and
`2∂_ρκ + κ/ρ = 0`. -/
theorem gtCtK_riemannFunction {σ : ℝ} (hσ : 0 < σ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => sideK q.1 σ q.2) (sideRegion σ) ∧
    (∀ p ∈ sideRegion σ,
      fderivWithin ℝ (fun q => fderivWithin ℝ (fun q' : ℝ × ℝ => sideK q'.1 σ q'.2)
          (sideRegion σ) q (1, 0)) (sideRegion σ) p (1, 0) +
        fderivWithin ℝ (fun q' : ℝ × ℝ => sideK q'.1 σ q'.2) (sideRegion σ) p (1, 0) / p.1 -
        fderivWithin ℝ (fun q => fderivWithin ℝ (fun q' : ℝ × ℝ => sideK q'.1 σ q'.2)
          (sideRegion σ) q (0, 1)) (sideRegion σ) p (0, 1) = 0) ∧
    (∀ ρ : ℝ, σ ≤ ρ →
      sideK ρ σ (ρ - σ) = sideKappa ρ σ ∧ sideK ρ σ (-(ρ - σ)) = sideKappa ρ σ ∧
      2 * deriv (fun r => sideKappa r σ) ρ + sideKappa ρ σ / ρ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ContDiffOn ℝ ∞ (sideKExt σ) (sideRegion σ) := fun q hq =>
      (contDiffAt_sideKExt hσ (sideRegion_subset_open hσ hq)).contDiffWithinAt
    exact h.congr fun q hq => sideK_eq_ext hσ hq
  · intro p hp
    have hpo := sideRegion_subset_open hσ hp
    rw [fderivWithin_fderivWithin_sideK hσ hp, fderivWithin_fderivWithin_sideK hσ hp,
      fderivWithin_sideK hσ hp, fderiv_fderiv_sideKExt_r hσ hpo, fderiv_fderiv_sideKExt_s hσ hpo,
      fderiv_sideKExt_r hσ hpo, gRR_add_sub_eq hσ p hpo.1, lgOde_eq_zero (one_le_sideZ hσ hp),
      mul_zero]
  · intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hσ hρ
    have h1 : sideZ ρ σ (ρ - σ) = 1 := sideZ_char hρ0.ne' hσ.ne' rfl
    have h2 : sideZ ρ σ (-(ρ - σ)) = 1 := sideZ_char hρ0.ne' hσ.ne' (by ring)
    refine ⟨by rw [sideK, h1, legendreP_one, mul_one, sideKappa],
      by rw [sideK, h2, legendreP_one, mul_one, sideKappa], ?_⟩
    have hd : HasDerivAt (fun r => sideKappa r σ) ((1 / 2) * (-(sM σ ρ) / (2 * ρ))) ρ :=
      (hasDerivAt_sM hσ hρ0).const_mul (1 / 2 : ℝ)
    rw [hd.deriv, sideKappa]
    unfold sM
    field_simp
    ring

end CriticalCollapse.LegendreK
