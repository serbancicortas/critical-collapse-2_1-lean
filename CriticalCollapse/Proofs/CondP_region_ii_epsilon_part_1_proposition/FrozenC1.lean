module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenLapseReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenScalarEnergy
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem EpsChainB NCData FirstStripCorrected

set_option autoImplicit false

/-- Transfer the six C¹ difference rows to the precise physical and power
chart derivatives in the frozen proposition. -/
theorem firstStrip_frozenC1 {n : ℕ} (hn : 4 ≤ n) {Λ a ε η C : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he₁ : ε < 1)
    {D1 D_bg P_full : Set (ℝ × ℝ)}
    {Ω2ε rε φε Ω2 r φ Ω2BgV rBgV φBgV Ω2Veε rVeε φVeε : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1-ε)*b0c n)^2) :
    let c := b0c n
    let α := alphaC c
    let N : ℝ := n
    let nε : ℝ := 1 / (2 * (1 - ((1-ε)*c)^2))
    let S1 := RrChainC.firstStrip c Λ a ε
    let coordVε := coordVEpsMap c ε
    let S1V := (fun p : ℝ × ℝ => (p.1,coordVε p.2)) '' S1
    let T := EpsChainB.firstStripV n c Λ a ε
    let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
    let γε := lapseGamma D1 Ω2ε rε
    let γ_bg := lapseGamma D_bg Ω2 r
    let γV_bg := lapseGamma P_full Ω2BgV rBgV
    S1 ⊆ D1 → S1 ⊆ D_bg → T ⊆ P_full →
    UniqueDiffOn ℝ S1 → UniqueDiffOn ℝ D1 → UniqueDiffOn ℝ D_bg → UniqueDiffOn ℝ P_full →
    ContDiffOn ℝ 2 rε D1 → ContDiffOn ℝ 2 φε D1 → ContDiffOn ℝ 2 γε D1 →
    ContDiffOn ℝ 2 r D_bg → ContDiffOn ℝ 2 φ D_bg → ContDiffOn ℝ 2 γ_bg D_bg →
    ContDiffOn ℝ 2 rBgV P_full → ContDiffOn ℝ 2 φBgV P_full → ContDiffOn ℝ 2 γV_bg P_full →
    EqOn (rBgV ∘ toUV n) r S1 → EqOn (φBgV ∘ toUV n) φ S1 → EqOn (γV_bg ∘ toUV n) γ_bg S1 →
    (∀ p ∈ S1, rVeε (p.1,coordVε p.2) = rε p ∧ φVeε (p.1,coordVε p.2) = φε p ∧
      Ω2Veε (p.1,coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) →
    (∀ z ∈ T,
      let x := |z.1|
      let y := |z.2|
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let scaled := fun q => (1-ε)*φBgV q
      |R z - rBgV z| ≤ C * ε * x^(c^2 + 2 - η) ∧
      |differenceU T R rBgV z| ≤ C * ε * x^(2 - η) ∧
      |differenceV T n ε (partialU T R) (partialU T rBgV) z| ≤
        C * ε * (x^(c^2 + 1 - η) + y^(2 * N - 1 - η) * x^(-1 : ℝ)) ∧
      |differenceU T Φ scaled z| ≤ C * ε * x^(1 - α - η) ∧
      |differenceV T n ε Φ scaled z| ≤
        C * ε * (x^(c^2 + 1 - η) + y^(N - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
      |differenceV T n ε (γε ∘ inv) (γ_bg ∘ inv) z| ≤
        C * ε * (x^(c^2 - 1 - η) + y^(2 * N - 2 - η) * x^(-c^2 - 4))) →
    (∀ p ∈ S1,
      let V := coordV n p.2
      let qε : ℝ × ℝ := (p.1, coordVε p.2)
      let q0 : ℝ × ℝ := (p.1, V)
      |rε p - r p| ≤ C * (ε * |p.1| ^ (c ^ 2 + 2 - η)) ∧
      |partialU D1 rε p - partialU D_bg r p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
      |partialV S1V (partialU S1V rVeε) qε - partialV P_full (partialU P_full rBgV) q0| ≤
        C * (ε * |p.1| ^ (c ^ 2 + 1 - η) + ε * |V| ^ (2 * N - 1 - η) * |p.1| ^ (-1 : ℝ)) ∧
      |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤ C * (ε * |p.1| ^ (1 - α - η)) ∧
      |partialV S1V φVeε qε - (1 - ε) * partialV P_full φBgV q0| ≤
        C * (ε * |p.1| ^ (c ^ 2 + 1 - η) + ε * |V| ^ (N - 1 - η) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S1V (lapseGamma S1V Ω2Veε rVeε) qε - partialV P_full γV_bg q0| ≤
        C * (ε * |p.1| ^ (c ^ 2 - 1 - η) + ε * |V| ^ (2 * N - 2 - η) * |p.1| ^ (-c ^ 2 - 4))) := by
  intro c α N nε S1 coordVε S1V T inv γε γ_bg γV_bg hSD hSB hTP hS hD hDb hP
    hrε hφε hγε hr hφ hγ_bg hrBg hφBg hγV_bg hR hΦ hΓ hFields hRows p hp V qε q0
  have hEnd : Rrx294.epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε (uEps ε) hΛ
    (mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)).ne' (uEps_neg he)
  have hNeg : ∀ x ∈ S1, x.2 < 0 := fun x hx => hx.2.trans_lt hEnd
  have hpT : toUV n p ∈ T := mem_image_of_mem (toUV n) hp
  have hpP := hTP hpT
  have hRadius := firstStrip_frozenFieldReadings hn hb hNeg hSD hSB hS hD hDb hP hrε hrBg hr hR
    hTP (fun q hq => (hFields q hq).1) p hp
  have hScaled : EqOn ((fun q => (1-ε)*φBgV q) ∘ toUV n) (fun q => (1-ε)*φ q) S1 :=
    fun q hq => congrArg ((1-ε)*·) (hΦ hq)
  have hScalar := firstStrip_frozenFieldReadings hn hb hNeg hSD hSB hS hD hDb hP hφε
    (contDiffOn_const.mul hφBg) (contDiffOn_const.mul hφ) hScaled hTP (fun q hq => (hFields q hq).2.1) p hp
  have hLapse := firstStrip_frozenLapseDifference hn hb hNeg hSD hSB hS hD hDb hP hrε hγε hγ_bg hγV_bg hΓ
    hTP (fun q hq => (hFields q hq).1) (fun q hq => (hFields q hq).2.2) p hp
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hRows (toUV n p) hpT
  have hinv : inv (toUV n p) = p := Prod.ext rfl (b0vOfV_b0Vchart hn (hNeg p hp))
  change |rε (inv (toUV n p)) - rBgV (toUV n p)| ≤ _ at h0
  rw [hinv, show rBgV (toUV n p) = r p from hR hp] at h0
  have hR1 : differenceU T (rε ∘ inv) rBgV (toUV n p) = partialU D1 rε p - partialU D_bg r p := hRadius.1
  have hR2 : differenceV T n ε (partialU T (rε ∘ inv)) (partialU T rBgV) (toUV n p) =
      partialV S1V (partialU S1V rVeε) qε - partialV P_full (partialU P_full rBgV) q0 := hRadius.2.2.1
  have hΦ1 : differenceU T (φε ∘ inv) (fun q => (1-ε)*φBgV q) (toUV n p) =
      partialU D1 φε p - partialU D_bg (fun q => (1-ε)*φ q) p := hScalar.1
  have hΦ2 : differenceV T n ε (φε ∘ inv) (fun q => (1-ε)*φBgV q) (toUV n p) =
      partialV S1V φVeε qε - partialV P_full (fun q => (1-ε)*φBgV q) q0 := hScalar.2.1
  have hΓ1 : differenceV T n ε (γε ∘ inv) (γ_bg ∘ inv) (toUV n p) =
      partialV S1V (lapseGamma S1V Ω2Veε rVeε) qε - partialV P_full γV_bg q0 := hLapse
  rw [hR1] at h1
  rw [hR2] at h2
  rw [hΦ1,GT03.partialU_const_mul _ (hDb _ (hSB hp)) (hφ.differentiableOn (by norm_num) _ (hSB hp))] at h3
  have hΦV : partialV P_full (fun q => (1-ε)*φBgV q) q0 = (1-ε)*partialV P_full φBgV q0 :=
    GT03.partialV_const_mul _ (hP _ hpP) (hφBg.differentiableOn (by norm_num) _ hpP)
  rw [hΦ2,hΦV] at h4
  rw [hΓ1] at h5
  have hV : (toUV n p).2 = V := rfl
  rw [hV] at h2 h4 h5
  have hU : (toUV n p).1 = p.1 := rfl
  rw [hU] at h0 h1 h2 h3 h4 h5
  exact ⟨by simpa only [mul_assoc] using h0, by simpa only [mul_assoc] using h1,
    by simpa only [mul_assoc,mul_add] using h2,
    by simpa only [mul_assoc] using h3,
    by simpa only [mul_assoc,mul_add] using h4,
    by simpa only [mul_assoc,mul_add] using h5⟩

end CriticalCollapse.Cond
