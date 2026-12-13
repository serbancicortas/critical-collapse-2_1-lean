module

public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.EXT_D2
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.P66ExtB.PhysicalJacobian
import CriticalCollapse.Proofs.P66ExtB.PhysicalActualTransfer
import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification
import CriticalCollapse.Proofs.Remainder.BootCutoff
import CriticalCollapse.Proofs.Remainder.ExteriorC1Assembly
import CriticalCollapse.Proofs.Remainder.D2Assembly
import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA
open scoped Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Second outgoing differences on the common exterior rectangle. The audited
target provides the pointwise EXT-BOOT bounds as premises, so the predecessor
argument preserves the fixed interface. -/
theorem EXT_D2_of_skel (h_EXT_BOOT : Skel.EXT_BOOT) : Skel.EXT_D2 := by
  intro n hn Λ _hΛ c q α β κ η hη CE _hCE CS hCS CD hCD C_cut _hC_cut CBoot hCBoot A κJ κ₁
  obtain ⟨hηq, hq1, hgap, _⟩ := exterior_boot_source_exponents n hn hη.2
  have hq : 0 ≤ q := sq_nonneg c
  have hα : α ≤ 2 := by linarith only [hgap, hη.1]
  have hη01 : η ∈ Icc (0 : ℝ) 1 := ⟨hη.1.le, hηq.trans hq1⟩
  have hCSpos : 0 < CS := zero_lt_one.trans_le hCS
  obtain ⟨KC, hKC, HC⟩ := extC1_from_source_estimates (Λ := Λ)
    hCSpos.le hCBoot.le hCD.le (by linarith only [hq] : -1 ≤ q) hq1 hη01
  obtain ⟨C, hC, HD⟩ := extD2_from_physical_first_order (Λ := Λ)
    hCSpos hKC hCBoot.le hq hα hη01 hηq
  -- Choose the cone cutoff so its terminal coordinate forces ε below δ.
  obtain ⟨δ, hδ, hsmallδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (bn01_rpow_le_eps hη.1)
  let U := min 1 |uEps δ|
  have hU : 0 < U := lt_min zero_lt_one (abs_pos.mpr (uEps_neg hδ).ne)
  have hU1 : U ≤ 1 := min_le_left _ _
  refine ⟨U, hU, hU1, C, hC, ?_⟩
  intro uIn₀ huIn₀ V₀ _hV₀ Ω r φ DB D sizeRows hphysical _hcenter hbackground hbgSize
    VSharp VFlat r₀ rIn _hrIn uIn huIn _hrFlat ε hε b old γ χ VEnd V I K Q XL
    hub hb _hcut hwidth _hwidthV₀ hwidthEnd _hEnd hsub hVzero _hVmap _hJac _hJ2
    D₂ Ω₂ r₂ φ₂ _h₂ _h₂edge XB dev hexterior hextSize hedge ω ωε _htrans hboot
  have huInOne : -1 ≤ uIn := (neg_le_neg hU1).trans (huIn₀.1.trans huIn.1)
  have hε1 : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le.trans (min_le_left _ _)⟩
  have hεδ : ε < δ := by
    by_contra! hδε
    have hbδ : b ≤ uEps δ :=
      bn01_strictAntiOn.antitoneOn hδ hε.1 hδε
    have hδu : uEps δ ≤ uIn := calc
      uEps δ = -|uEps δ| := by rw [abs_of_neg (uEps_neg hδ), neg_neg]
      _ ≤ -U := neg_le_neg (min_le_right _ _)
      _ ≤ uIn := huIn₀.1.trans huIn.1
    exact (not_lt_of_ge (hbδ.trans hδu)) hub
  have hsmall : |b|^η ≤ ε := hsmallδ ⟨hε.1, hεδ⟩
  have hQD : Q ⊆ D := fun _ hp => (hsub hp).1
  have hQK : Q ⊆ K := fun _ hp => (hsub hp).2
  have hQDB : Q ⊆ DB := by
    intro p hp
    obtain ⟨hu, hv⟩ := hQD hp
    exact ⟨hu.1, hu.2, (b0Vchart_neg (n := n) hu.2).le.trans hv.1, hv.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hub).prod (uniqueDiffOn_Icc hwidth.1)
  have hbg := Model2.isDoubleNullSolution_mono hbackground hQD hQ
  have hext := Model2.isDoubleNullSolution_mono hexterior hQK hQ
  have hbg₂ := Trans.isDoubleNullSolution_of_le hbg (j := 2) le_rfl (by norm_num)
  have hext₂ := Trans.isDoubleNullSolution_of_le hext (j := 2) le_rfl (by norm_num)
  have onU {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQS : Q ⊆ S) (hf : ContDiffOn ℝ 1 f S) :
      EqOn (partialU Q f) (partialU S f) Q :=
    fun p hp => Model2.partialU_subset hQS hQ hp (hf.differentiableOn one_ne_zero p (hQS hp))
  have onV {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQS : Q ⊆ S) (hf : ContDiffOn ℝ 1 f S) :
      EqOn (partialV Q f) (partialV S f) Q :=
    fun p hp => Model2.partialV_subset hQS hQ hp (hf.differentiableOn one_ne_zero p (hQS hp))
  have onVV {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQS : Q ⊆ S) (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 2 f S) :
      EqOn (partialV Q (partialV Q f)) (partialV S (partialV S f)) Q :=
    fun p hp => exterior_iterate_partialV_subset hQS hQ hS hf 2 le_rfl hp
  have ruBg := onU hQD (hbackground.2.2.2.1.of_le (by norm_num))
  have ruExt := onU hQK (hexterior.2.2.2.1.of_le (by norm_num))
  have rvBg := onV hQD (hbackground.2.2.2.1.of_le (by norm_num))
  have rvExt := onV hQK (hexterior.2.2.2.1.of_le (by norm_num))
  have rvvBg := onVV hQD hbackground.2.1 (hbackground.2.2.2.1.of_le (by norm_num))
  have rvvExt := onVV hQK hexterior.2.1 (hexterior.2.2.2.1.of_le (by norm_num))
  have fuBg := onU hQD (hbackground.2.2.2.2.1.of_le (by norm_num))
  have fuExt := onU hQK (hexterior.2.2.2.2.1.of_le (by norm_num))
  have fvBg := onV hQD (hbackground.2.2.2.2.1.of_le (by norm_num))
  have fvExt := onV hQK (hexterior.2.2.2.2.1.of_le (by norm_num))
  have fvvBg := onVV hQD hbackground.2.1 (hbackground.2.2.2.2.1.of_le (by norm_num))
  have fvvExt := onVV hQK hexterior.2.1 (hexterior.2.2.2.2.1.of_le (by norm_num))
  have logBg := onV hQD ((hbackground.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hbackground.2.2.2.2.2.1 p hp).ne'))
  have logExt := onV hQK ((hexterior.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hexterior.2.2.2.2.2.1 p hp).ne'))
  have hcorner : dev.radius (b, 0) = r (b, 0) := by
    have hEnd0 : 0 ≤ VEnd := (by linarith only [hwidth.1] : 0 ≤ 2 * VSharp).trans hwidthEnd
    have hp : (b, (0 : ℝ)) ∈ dataR uIn b 0 VEnd := Or.inl ⟨rfl, le_rfl, hEnd0⟩
    calc
      dev.radius (b, 0) = (rectangleDatum b XB XL (b, 0)).1 := dev.data.2.1 hp
      _ = r (b, 0) := by simp [rectangleDatum, XL, hVzero]
  have hzero (u : ℝ) (hu : u ∈ I) :
      |partialU Q dev.radius (u, 0) - partialU Q r (u, 0)| ≤ CD*ε*|u|^(2-η) := by
    have hp : (u, (0 : ℝ)) ∈ Q := ⟨hu, le_rfl, hwidth.1.le⟩
    obtain ⟨hg, _, hrTrace, _, _⟩ := hedge u hu
    have hrDB := onU hQDB (hphysical.2.2.2.1.of_le (by norm_num)) hp
    rw [ruExt hp, hrTrace, hrDB]
    simp only [Gt36.bondiGammabar, ← mul_sub, abs_mul] at hg
    norm_num at hg
    linarith only [hg, abs_nonneg (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0))]
  simp only [Q, exteriorRectangle] at ruBg ruExt rvBg rvExt rvvBg rvvExt
  simp only [Q, exteriorRectangle] at fuBg fuExt fvBg fvExt fvvBg fvvExt logBg logExt
  have hC1 := HC uIn b VSharp ε α hub hb huInOne hwidth hε1.1
    Ω r φ dev.lapse dev.radius dev.scalar hbg₂ hext₂
    (fun p hp => ⟨(hbgSize p (hQD hp)).2.2.2.2.2.2.2.1,
      (hextSize p (hQK hp)).2.2.2.2.2.2.2.1,
      by
        obtain ⟨hrL, hrH, _⟩ := hbgSize p (hQD hp)
        rwa [abs_of_nonneg ((by positivity : 0 ≤ |p.1| / CS).trans hrL)]⟩)
    hcorner hzero
    (fun p hp => by rw [fvExt hp, fvBg hp, fuExt hp, fuBg hp, rvExt hp, rvBg hp]
                    exact hboot p hp)
  have H := HD uIn b VSharp ε hub hb huInOne hwidth hε1 hsmall
    Ω r φ dev.lapse dev.radius dev.scalar hbg hext
    (fun p hp => by
      obtain ⟨hrL, hrH, huL, huH, hvL, hvH, _, hL, hfu, hf, hr, _⟩ := hbgSize p (hQD hp)
      obtain ⟨heL, heH, heuL, heuH, hevL, hevH, _, heLapse, hefu, hef, her, _⟩ :=
        hextSize p (hQK hp)
      obtain ⟨hfV, hlogV⟩ := hf 1 (by norm_num)
      obtain ⟨hefV, helogV⟩ := hef 1 (by norm_num)
      have hrVV := hr 2 (by norm_num)
      have herVV := her 2 (by norm_num)
      have hfVV := (hf 2 (by norm_num)).1
      have hefVV := (hef 2 (by norm_num)).1
      have absU {z : ℝ} (hl : CS⁻¹ ≤ -z) (hh : -z ≤ CS) : |z| ≤ CS := by
        rw [abs_of_nonpos (by linarith only [hl, inv_nonneg.mpr hCSpos.le])]
        exact hh
      have hv0 := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hvL
      have hev0 := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hevL
      have hr0 := (by positivity : 0 ≤ |p.1|/CS).trans hrL
      have her0 := (by positivity : 0 ≤ |p.1|/CS).trans heL
      rw [ruBg hp, ruExt hp, rvBg hp, rvExt hp, rvvBg hp, rvvExt hp,
        fuBg hp, fuExt hp, fvBg hp, fvExt hp, fvvBg hp, fvvExt hp, logBg hp, logExt hp,
        abs_of_nonneg hv0, abs_of_nonneg hev0, abs_of_nonneg hr0, abs_of_nonneg her0,
        abs_of_pos (hbg.2.2.2.2.2.1 p hp),
        abs_of_pos (hext.2.2.2.2.2.1 p hp)]
      simp only [β, Function.iterate_succ_apply',
        Function.iterate_zero, id_eq, Nat.cast_one, one_mul, Nat.cast_ofNat]
        at hfV hlogV hefV helogV hrVV herVV hfVV hefVV
      simp only [show (q+1)+1 = q+2 by ring, add_sub_cancel_right,
        mul_comm CS⁻¹, ← div_eq_mul_inv]
      exact ⟨⟨hrL, hrH, heL, heH, absU huL huH, absU heuL heuH, hvH, hevH,
        hrVV, herVV, hfV, hefV, hfVV, hfu, hefu, hL, heLapse⟩, hlogV, helogV, hefVV⟩)
    (fun p hp => (hC1 p hp).1)
    (fun p hp => by rw [fvExt hp, fvBg hp, fuExt hp, fuBg hp, rvExt hp, rvBg hp]
                    exact hboot p hp)
  intro p hp
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have reweight (t : ℝ) :
      C*ε*|p.1|^(t-η) = C*(ε*|p.1|^(-η))*|p.1|^t := by
    rw [show t-η = -η+t by ring, Real.rpow_add hx]
    ring
  have hpD2 := H p hp
  rw [logBg hp, logExt hp, rvvBg hp, rvvExt hp, fvvBg hp, fvvExt hp] at hpD2
  simpa only [β, ω, ωε, reweight] using hpD2

end CriticalCollapse.Cond
