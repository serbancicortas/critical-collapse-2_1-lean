module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AnalyticRows
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenC1
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenBondiC2

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem NCData FirstStripCorrected
set_option autoImplicit false

/-- Read all three analytic blocks on the physical strip and the two frozen
outgoing charts with their actual derivative domains. -/
theorem firstStrip_frozenPrintedRows {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ Cbg ε η C : ℝ}
    (hΛ : Λ < 0) (ha : uIn < 0) (hV : 0 < V₀) (he : ε ∈ Ioo 0 1)
    {Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ}
    (bg : IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV)
    (dom : regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn = b0D uIn) :
    let c := b0c n
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let αε := alphaC cε
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        ∀ Ω2ε rε φε Ω2Veε rVeε φVeε : ℝ × ℝ → ℝ,
          let Hhat : ℝ → ℝ := hHatFn c Λ uIn ε r
          let VCε : ℝ → ℝ := fun u' => coordV n (vCurve cε Λ u')
          let uCε : ℝ → ℝ := fun V' => uCurve cε Λ (-|V'| ^ (2 * N))
          let uCVε : ℝ → ℝ := fun W => uCurve cε Λ (-|W| ^ (2 * nε))
          S1 = RrChainC.firstStrip c Λ uIn ε → D1 ⊆ D_bg → UniqueDiffOn ℝ S1 →
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε → (∀ p ∈ D1, 0 < partialV D1 rε p) →
          (∀ p ∈ S1, rVeε (p.1,coordVε p.2) = rε p ∧ φVeε (p.1,coordVε p.2) = φε p ∧
            Ω2Veε (p.1,coordVε p.2) = 2*nε*|coordVε p.2|^(2*nε-1)*Ω2ε p) →
          firstStripAnalyticRows n c Λ uIn ε η C D1 D_bg Ω2ε rε φε Ω2 r φ rBgV φBgV →
          -- Difference bootstrap `(A1 II diffference)`–`(A4 II diffference)` (L.2576–2579)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let dVφ : ℝ × ℝ → ℝ := fun q =>
              partialV S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialV P_full φBgV q
            let dUφ : ℝ × ℝ → ℝ := fun q =>
              partialU S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialU P_full φBgV q
            (∫ V' in VCε p.1..V, dVφ (p.1, V') ^ 2) +
                (∫ u' in p.1..uCε V, ∫ V' in VCε u'..V, |u'|⁻¹ * dVφ (u', V') ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ (2 - (8 * N - 1) / (2 * N ^ 2) - 2 * η)) ∧
            (∫ u' in p.1..uCε V, |u'| ^ (c ^ 2) * dUφ (u', V) ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ ((5 * N - 1) / (4 * N ^ 2) - 2 * η)) ∧
            |(γε p)⁻¹ - (γ_bg p)⁻¹| ≤
              C * (ε * (|p.2 / p.1| ^ (c ^ 2 - η) + |p.1| ^ (2 - η))) ∧
            |partialV S1V rVeε (p.1, coordVε p.2) - partialV P_full rBgV (p.1, V)| ≤
              C * (ε * (|V| ^ (2 * N - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)))) ∧
          -- `C¹` double-null difference estimates (L.2609–2611)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let qε : ℝ × ℝ := (p.1, coordVε p.2)
            let q0 : ℝ × ℝ := (p.1, V)
            |rε p - r p| ≤ C * (ε * |p.1| ^ (c ^ 2 + 2 - η)) ∧
            |partialU D1 rε p - partialU D_bg r p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |partialV S1V (partialU S1V rVeε) qε - partialV P_full (partialU P_full rBgV) q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) + ε * |V| ^ (2 * N - 1 - η) * |p.1| ^ (-1 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |partialV S1V φVeε qε - (1 - ε) * partialV P_full φBgV q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) +
                ε * |V| ^ (N - 1 - η) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S1V (lapseGamma S1V Ω2Veε rVeε) qε - partialV P_full γV_bg q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 - 1 - η) +
                ε * |V| ^ (2 * N - 2 - η) * |p.1| ^ (-c ^ 2 - 4))) ∧
          -- Bondi `C²` difference estimates `(Bondi gamma diff RII)`–`(Bondi drn phi diff RII)`
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))) := by
  intro c t d αε α N m DB DBV P OB R F I S D pow T Oe re fe L W Ψ H VC uc uCV eqS sub unique sol pos fields rows
  have hb : 0 < 1-((1-ε)*c)^2 := by
    have hle := mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith only [he.1] : 1-ε ≤ 1)
    exact sub_pos.mpr ((pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr he.2).le (b0Par_c_pos n hn).le) hle 2).trans_lt
      (b0Par_c_sq_mem n hn).1.2)
  obtain ⟨_,full,_,_,_,_,paper,vFull⟩ := firstStrip_fullConeBackground hn hΛ ha hV bg dom
  change IsDoubleNullSolution 3 Λ P OB R F at full
  change ∀ p ∈ P, 0 < partialV P R p at vFull
  have bsol : IsDoubleNullSolution 3 Λ DB Ω2 r φ := bg.1 3 (by decide)
  have bslope : ∀ p ∈ DB, 0 < partialV DB r p := bg.2.2.2.2.2.1
  have gammaReg {T : Set (ℝ × ℝ)} {o r f : ℝ × ℝ → ℝ}
      (H : IsDoubleNullSolution 3 Λ T o r f) (v : ∀ p ∈ T, 0 < partialV T r p) :
      ContDiffOn ℝ 2 (lapseGamma T o r) T := (H.2.2.1.of_le (by norm_num)).div
        (Calc.contDiffOn_partialV (n := 2) H.2.1 (H.2.2.2.1.of_le (by norm_num))) (fun p hp => (v p hp).ne')
  let S' := RrChainC.firstStrip c Λ uIn ε
  have sd : S' ⊆ D := fun _ hp => Or.inr (eqS.symm ▸ hp)
  have sb : S' ⊆ DB := sd.trans sub
  have tp : EpsChainB.firstStripV n c Λ uIn ε ⊆ P := by
    rintro _ ⟨p,hp,rfl⟩
    exact Or.inl ⟨p,sb hp,rfl⟩
  have hr : EqOn (R ∘ toUV n) r S' := fun p hp => (paper p (dom ▸ sb hp)).2.1
  have hf : EqOn (F ∘ toUV n) φ S' := fun p hp => (paper p (dom ▸ sb hp)).2.2
  have hg := (firstStrip_fullConeLapseReading hn hΛ ha hV bg dom).mono sb
  have ff := fun p (hp : p ∈ S') => fields p (eqS.symm ▸ hp)
  have ud : UniqueDiffOn ℝ S' := (congrArg (UniqueDiffOn ℝ) eqS).mp unique
  obtain ⟨en,fr,bd⟩ := rows
  have A := firstStrip_frozenBootstrap hn hΛ he.1 he.2 hb sd sb tp ud sol.2.1 bsol.2.1 full.2.1
    (sol.2.2.2.1.of_le (by norm_num)) (sol.2.2.2.2.1.of_le (by norm_num))
    (bsol.2.2.2.1.of_le (by norm_num)) (bsol.2.2.2.2.1.of_le (by norm_num))
    (full.2.2.2.1.of_le (by norm_num)) (full.2.2.2.2.1.of_le (by norm_num))
    hr hf (fun p hp => ⟨(ff p hp).1,(ff p hp).2.1⟩) en
  have B := firstStrip_frozenC1 hn hΛ he.1 he.2 hb sd sb tp ud sol.2.1 bsol.2.1 full.2.1
    (sol.2.2.2.1.of_le (by norm_num)) (sol.2.2.2.2.1.of_le (by norm_num)) (gammaReg sol pos)
    (bsol.2.2.2.1.of_le (by norm_num)) (bsol.2.2.2.2.1.of_le (by norm_num)) (gammaReg bsol bslope)
    (full.2.2.2.1.of_le (by norm_num)) (full.2.2.2.2.1.of_le (by norm_num)) (gammaReg full vFull)
    hr hf hg ff fr
  have J := firstStrip_frozenBondiC2 bd
  have powerDom : ((fun p : ℝ × ℝ => (p.1,coordVEpsMap c ε p.2)) '' S') = T :=
    congrArg ((fun p : ℝ × ℝ => (p.1,coordVEpsMap c ε p.2)) '' ·) eqS.symm
  exact ⟨fun p hp => by simpa only [T,pow,eqS,c] using A p (eqS ▸ hp),
    fun p hp => by simpa only [T,pow,eqS,c] using B p (eqS ▸ hp),
    fun p hp => J p (eqS ▸ hp)⟩

end CriticalCollapse.Cond
