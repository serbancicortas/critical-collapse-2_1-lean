module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenNullReadings
import CriticalCollapse.Proofs.B0ChainB.PaperChart
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FullConeBackground
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData FirstStripCorrected

set_option autoImplicit false

/-- On the full-cone lift of the frozen background, the chart lapse ratio
pulls back to the physical lapse ratio even when the first strip meets the
background's Region I. -/
theorem firstStrip_fullConeLapseReading {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ Cbg : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hD : regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a = b0D a) :
    let Db := regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a
    let P := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' Db ∪ regionExt a V₀
    let O := fun q => if q.2 < 0 then
      2 * (n : ℝ) * |q.2|^(2 * (n : ℝ) - 1) * Ω (q.1, -|q.2|^(2 * (n : ℝ))) else ΩV q
    let R := fun q => if q.2 < 0 then r (q.1, -|q.2|^(2 * (n : ℝ))) else rV q
    EqOn (lapseGamma P O R ∘ toUV n) (lapseGamma Db Ω r) Db := by
  intro Db P O R
  change Db = b0D a at hD
  obtain ⟨hP,hSol,_,_,_,_,hPhys,_⟩ := firstStrip_fullConeBackground hn hΛ ha hV₀ hBg hD
  change P = b0P n a V₀ at hP
  change IsDoubleNullSolution 3 Λ P O R _ at hSol
  rw [hP] at hSol
  have hPaper := B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hSol
  intro p hp
  have hp' := hD ▸ hp
  have hRp : EqOn (R ∘ toUV n) r (b0D a) := fun q hq => (hPhys q hq).2.1
  have hDr := (Calc.partialV_congr hRp hp').symm.trans (hPaper.2 p hp')
  have hΩ := (hPhys p hp').1.symm
  change O (toUV n p)/partialV P R (toUV n p) = Ω p/partialV Db r p
  rw [hD, hP, hDr, hΩ]
  change _ = (O (toUV n p) / (2 * (n : ℝ) * |b0VGamma n p.2|^(2 * (n : ℝ)-1))) /
    (_ / (2 * (n : ℝ) * |b0VGamma n p.2|^(2 * (n : ℝ)-1)))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hJ : 0 < 2 * (n : ℝ) * |b0VGamma n p.2|^(2 * (n : ℝ) - 1) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hp'.2.2).ne) _)
  exact (div_div_div_cancel_right₀ hJ.ne' _ _).symm

/-- The sixth double-null row uses the two actual chart lapse ratios and
within-domain outgoing derivatives at the same physical label. -/
theorem firstStrip_frozenLapseDifference {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {S D Db P : Set (ℝ × ℝ)} {Ω r ΩPower rPower ΩBg rBg ΩB rB : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1-ε)*b0c n)^2)
    (hNeg : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D) (hSB : S ⊆ Db)
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ Db)
    (hP : UniqueDiffOn ℝ P) (hr : ContDiffOn ℝ 2 r D)
    (hγ : ContDiffOn ℝ 2 (lapseGamma D Ω r) D)
    (hγBg : ContDiffOn ℝ 2 (lapseGamma Db ΩBg rBg) Db)
    (hγB : ContDiffOn ℝ 2 (lapseGamma P ΩB rB) P)
    (hBgEq : EqOn (lapseGamma P ΩB rB ∘ toUV n) (lapseGamma Db ΩBg rBg) S) :
    let F := fun p : ℝ × ℝ => (p.1, coordVEpsMap (b0c n) ε p.2)
    let T₁ := F '' S
    let m : ℝ := 1/(2*(1-((1-ε)*b0c n)^2))
    let inv := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
    toUV n '' S ⊆ P →
    EqOn (rPower ∘ F) r S →
    (∀ p ∈ S, ΩPower (F p) = 2*m*|coordVEpsMap (b0c n) ε p.2|^(2*m-1)*Ω p) →
    ∀ p ∈ S,
      differenceV (toUV n '' S) n ε (lapseGamma D Ω r ∘ inv) (lapseGamma Db ΩBg rBg ∘ inv) (toUV n p) =
        partialV T₁ (lapseGamma T₁ ΩPower rPower) (F p) - partialV P (lapseGamma P ΩB rB) (toUV n p) := by
  intro F T₁ m inv hTP hrEq hΩ p hp
  have hγEq := firstStrip_frozenGammaPower hb hNeg hSD hS hD hr hrEq hΩ
  have hRead := (firstStrip_frozenFieldReadings hn hb hNeg hSD hSB hS hD hB hP
    hγ hγB hγBg hBgEq hTP hγEq p hp).2.1
  have hEq : EqOn (lapseGamma Db ΩBg rBg ∘ inv) (lapseGamma P ΩB rB) (toUV n '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    change lapseGamma Db ΩBg rBg (x.1, b0vOfV n (b0Vchart n x.2)) = _
    rw [b0vOfV_b0Vchart hn (hNeg x hx),Prod.eta]
    exact (hBgEq hx).symm
  unfold differenceV at hRead ⊢
  rw [Calc.partialV_congr hEq (mem_image_of_mem (toUV n) hp)]
  exact hRead

end CriticalCollapse.Cond
