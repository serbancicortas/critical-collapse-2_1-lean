module

public import CriticalCollapse.Proofs.CondO2_ID.Characteristic
public import CriticalCollapse.Proofs.CondO2_ID.Quotient
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.LocRi191.BackwardMixed
import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 DoubleNull Elem Geom NCData O2Chain

set_option autoImplicit false

/-- A uniform incoming cutoff places the whole characteristic in the bootstrap
set and the background domain. The endpoint and logarithm bounds include the
terminal matching point. -/
theorem o2Id_firstStripCharacteristic {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
      let ce := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      ∀ {S' : Set (ℝ × ℝ)}, IsBPast S S' → ∀ p ∈ S',
        0 < ce ^ 2 ∧ ce ^ 2 < 1 ∧ p.1 < 0 ∧ p.2 < 0 ∧ |p.2| ≤ 1 ∧
          vCurve ce Λ p.1 ≤ p.2 ∧ characteristicRegion ce Λ p.1 p.2 ⊆ S' ∩ b0D uIn := by
  intro c
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hcBounds : (7 / 8 : ℝ) ≤ c ^ 2 ∧ c ^ 2 < 1 :=
    RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hcPos : 0 < c ^ 2 := (by norm_num : (0 : ℝ) < 7 / 8).trans_le hcBounds.1
  obtain ⟨U, hU, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  refine ⟨U, hU, ?_⟩
  intro uIn huIn ε hε ce S S' hpast p hp
  have ha := uEps_neg hε.1
  have hce : 0 < ce ^ 2 := by
    dsimp only [ce, cEps]
    rw [mul_pow]
    exact mul_pos (sq_pos_of_ne_zero (by linarith [hε.2])) hcPos
  have hceHigh : ce ^ 2 < 1 := by
    have hfac : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    dsimp only [ce, cEps]
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg c) hfac).trans_lt hcBounds.2
  have hvEq := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε)
  have hgeom' (z : ℝ × ℝ) (hz : z ∈ S) :
      z.1 ∈ Icc uIn (uEps ε) ∧ z.2 < 0 ∧ |z.2| ≤ |z.1| ∧ |z.1| ≤ 1 :=
    hgeom uIn huIn ε hε z
      ⟨hz.1.1, hz.1.2.1.trans_lt ha, (hvEq z.1) ▸ hz.1.2.2.1, (hvEq (uEps ε)) ▸ hz.2⟩
  obtain ⟨hu, hv, hvu, hu1⟩ := hgeom' p (hpast.1 hp)
  refine ⟨hce, hceHigh, hu.2.trans_lt ha, hv, hvu.trans hu1,
    (hvEq p.1) ▸ (hpast.1 hp).1.2.2.1, ?_⟩
  intro z hz
  have hz' := o2Id_characteristicRegion_subset_firstStripPast hΛ hε.1 hce hpast hp hz
  obtain ⟨hzu, hzv, hzvu, _⟩ := hgeom' z (hpast.1 hz')
  have horder : z.1 ≤ z.2 := by
    rw [abs_of_neg hzv, abs_of_neg (hzu.2.trans_lt ha), neg_le_neg_iff] at hzvu
    exact hzvu
  exact ⟨hz', hzu.1, horder, hzv⟩

/-- The guarded quotient on the first-strip bootstrap set, for the perturbed
solution and the background pulled back from the barred chart. -/
theorem o2Id_firstStripQuotient {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
        let ce := cEps c ε
        let S := RrChainC.firstStrip c Λ uIn ε
        let DB := b0D uIn
        let Ω := paperLapse n Ωb
        let r := rb ∘ toUV n
        let φ := φb ∘ toUV n
        ∀ (D : Set (ℝ × ℝ)) (O R Φ : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 2 Λ D O R Φ →
        ∀ (S' : Set (ℝ × ℝ)), IsBPast S S' →
          (∀ p ∈ S', 0 < partialV D R p ∧ 0 < partialV DB r p) →
        ∀ p ∈ S',
          let u := p.1
          let v := p.2
          let b := uCurve ce Λ v
          let K := curveCoeffEps c Λ ε
          let q := fun D' O' R' s =>
            (|Λ| / 4) * |s| * Model2.renormLapse D' O' R' (s, vCurve ce Λ s)
          let E := fun D' O' R' Φ' d s =>
            Real.exp (printedJ D' O' R' Φ' d ce Λ s v - ∫ t in s..b, q D' O' R' t)
          let integral := fun D' O' R' Φ' d =>
            ∫ s in u..b, q D' O' R' s * |s| ^ (d ^ 2 * (ce ^ 2 + 2)) / E D' O' R' Φ' d s
          let x := fun D' O' R' Φ' d => |b| ^ (-(d ^ 2 * (ce ^ 2 + 2))) * integral D' O' R' Φ' d
          u < b →
            x D O R Φ ce / x DB Ω r φ c =
              Real.exp (-(ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)) +
                Real.log (K ^ (ce ^ 2 - c ^ 2) * (integral D O R Φ ce / integral DB Ω r φ c))) := by
  intro c
  obtain ⟨U, hU, hgeom⟩ := o2Id_firstStripCharacteristic hn hΛ
  refine ⟨U, hU, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBar ε hε ce S DB Ω r φ D O R Φ hD hSol S' hpast hR p hp
  obtain ⟨hc, _, _, hv, _, _, hchar⟩ := hgeom uIn huIn ε hε hpast p hp
  have hBg : IsDoubleNullSolution 2 Λ DB Ω r φ :=
    LocRi191.gtContU_solution_two (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBar).1
  exact o2Id_printedCharacteristicQuotient hSol hBg hc hΛ hv
    (fun z hz => hD (hpast.1 (hchar hz).1)) (fun z hz => (hchar hz).2)
    (fun z hz => (hR z (hchar hz).1).1) (fun z hz => (hR z (hchar hz).1).2)

end CriticalCollapse.Cond
