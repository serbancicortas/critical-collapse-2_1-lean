module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FullConeBackground
import CriticalCollapse.Proofs.GarfProv.Bridge
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.EpsChainB.FirstStripFixedConeLabels

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData RrChainC
set_option autoImplicit false

/-- The two field agreements from the full chart transfer the original
background predicate to the single triple used by the regional interfaces. -/
theorem firstStrip_normalizedBackground {n : ℕ} {Λ a V₀ Cbg : ℝ}
    (hΛ : Λ < 0)
    {Ω r φ ΩV rV φV ΩFull rFull φFull : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hDomain : regionI (b0c n) Λ a ∪ regionII (b0c n) Λ a = b0D a)
    (hV : let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
      EqOn ΩFull ΩV P ∧ EqOn rFull rV P ∧ EqOn φFull φV P)
    (hPaper : EqOn (paperLapse n ΩFull) Ω (b0D a) ∧
      EqOn (rFull ∘ toUV n) r (b0D a) ∧ EqOn (φFull ∘ toUV n) φ (b0D a)) :
    IsSection3to5Background n (b0c n) Λ a V₀ Cbg
      (paperLapse n ΩFull) (rFull ∘ toUV n) (φFull ∘ toUV n) ΩFull rFull φFull := by
  let c := b0c n
  let D := regionI c Λ a ∪ regionII c Λ a
  let P := regionIIV n c Λ a ∪ regionExt a V₀
  have hDPaper : D = b0D a := hDomain
  obtain ⟨eΩ, er, eφ⟩ := hDPaper.symm ▸ hPaper
  obtain ⟨eΩV, erV, eφV⟩ := hV
  have eU {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (e : EqOn f g S) :
      EqOn (partialU S f) (partialU S g) S := fun _ hp => DoubleNull.partialU_congr e hp
  have eV {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (e : EqOn f g S) :
      EqOn (partialV S f) (partialV S g) S := fun _ hp => DoubleNull.partialV_congr e hp
  have eLog : EqOn (fun p => Real.log (ΩFull p)) (fun p => Real.log (ΩV p)) P :=
    fun p hp => congrArg Real.log (eΩV hp)
  dsimp only [D, P, c, regionExt] at eΩ er eφ eΩV erV eφV eLog
  obtain ⟨hSol, hCenter, hCurve, hVSol, hCharts, hPos, hVPos, hExt⟩ := hBg
  refine ⟨fun k hk => GarfProv.solution_congr eΩ er eφ (hSol k hk),
    RiiOwnerA.riiBc_centerData_congr eΩ er eφ hCenter, ?_,
    GarfProv.solution_congr eΩV erV eφV hVSol, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpD : p ∈ D := Or.inr (by
      obtain ⟨hu, hu₀, hv⟩ := hp
      refine ⟨hu, hu₀, hv.ge, ?_⟩
      rw [hv]
      exact neg_lt_zero.mpr (mul_pos
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _))
        (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _)))
    simpa only [eΩ hpD, er hpD, eφ hpD, eU er hpD, eV er hpD, eU eφ hpD, eV eφ hpD]
      using hCurve p hp
  · intro p hp
    have hpD : p ∈ D := Or.inr hp
    have hpP : (p.1, coordV n p.2) ∈ P := Or.inl ⟨p, hp, rfl⟩
    simpa only [eΩ hpD, er hpD, eφ hpD, eΩV hpP, erV hpP, eφV hpP] using hCharts p hp
  · intro p hp
    simpa only [eV er hp] using hPos p hp
  · intro p hp
    simpa only [erV hp, eV erV hp] using hVPos p hp
  · intro p hp
    have hpP : p ∈ P := Or.inr hp
    simpa only [eΩV hpP, erV hpP, eφV hpP, eU erV hpP, eU eφV hpP, eU eΩV hpP,
      eV erV hpP, eV (eV erV) hpP, eV (eV (eV erV)) hpP, eV (eV (eV (eV erV))) hpP,
      eV eφV hpP, eV (eV eφV) hpP, eV (eV (eV eφV)) hpP,
      eV eLog hpP, eV (eV eLog) hpP, eV (eV (eV eLog)) hpP,
      eU (eV erV) hpP, eV (eU (eV erV)) hpP, eV (eV (eU (eV erV))) hpP,
      eV (eV (eV (eU (eV erV)))) hpP,
      eU (eV eφV) hpP, eV (eU (eV eφV)) hpP, eV (eV (eU (eV eφV))) hpP,
      eU (eV eLog) hpP, eV (eU (eV eLog)) hpP, eV (eV (eU (eV eLog))) hpP] using hExt p hp

/-- At fixed incoming time the physical crossing is strict for all sufficiently
small perturbations, so the guarded jumps apply on the parent's range. -/
theorem firstStrip_nativeCrossing {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ u ∈ Ico (-U) (0 : ℝ), ∃ E > 0, ∀ ε ∈ Ioo (0 : ℝ) E,
      vCurveEps (b0c n) Λ ε u < uEps ε := by
  obtain ⟨U,hU,H⟩ := EpsChainB.firstStrip_fixedConeLabels hn hΛ
  refine ⟨U,hU,?_⟩
  intro u hu
  obtain ⟨E,hE,H⟩ := H u hu
  refine ⟨min E (1/2),lt_min hE (by norm_num),?_⟩
  intro ε he
  have hlabel := (H ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩).2.1
  have hehalf := he.2.trans_le (min_le_right _ _)
  have hc := b0Par_c_pos n hn
  have hd : 0 < cEps (b0c n) ε := mul_pos (by linarith) hc
  have hdle : cEps (b0c n) ε ≤ b0c n := by
    change (1-ε)*b0c n ≤ b0c n
    nlinarith only [mul_nonneg he.1.le hc.le]
  have hpow : 0 < 1/(2*firstStripIndex (b0c n) ε) := by
    have hs := (pow_le_pow_left₀ hd.le hdle 2).trans_lt (b0Par_c_sq_mem n hn).1.2
    unfold firstStripIndex
    positivity [sub_pos.mpr hs]
  have hv := vCurveEps_neg (b0c n) Λ ε u hΛ hd.ne' hu.2
  have ht := uEps_neg he.1
  change -|vCurveEps (b0c n) Λ ε u|^_ < -|uEps ε|^_ at hlabel
  by_contra! h
  exact (not_lt_of_ge (neg_le_neg (Real.rpow_le_rpow (abs_nonneg _)
    (by simpa only [abs_of_neg hv,abs_of_neg ht] using neg_le_neg h) hpow.le))) hlabel

end CriticalCollapse.Cond
