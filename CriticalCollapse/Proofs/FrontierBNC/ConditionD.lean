module

public import CriticalCollapse.Proofs.FrontierORPH.BNCD
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Function B0 B0x287 B0ChainB Elem P51x289 BnChainA BnChainB BnChainC Bnc181 Gcc258
  DoubleNull B03265 GGGou2 Geom GtCt14 GtCore148 NCData Loc4b Rrx294 RrChainA RrChainC

/-- A continuous ambient outgoing derivative inherits its bounds from
a finite closed cover, also at points belonging to a degenerate piece. -/
private theorem outgoing_bound_of_piece_cover {I : Type*} [Finite I]
    {D : Set (ℝ × ℝ)} {P : I → Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hclosed : ∀ i, IsClosed (P i)) (hcover : (⋃ i, P i) = D)
    (hclosure : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D)
    (hb : ∀ i, ∀ p ∈ P i, |partialV (P i) f p| ≤ B) :
    ∀ p ∈ D, |partialV D f p| ≤ B := by
  let Q : Option I → Set (ℝ × ℝ) := fun i =>
    i.elim (interior D)ᶜ P
  have hQ (i : Option I) : IsClosed (Q i) := by
    cases i
    · exact isOpen_interior.isClosed_compl
    · exact hclosed _
  have hAll : (⋃ i, Q i) = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ interior D
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ▸ interior_subset hp : p ∈ ⋃ i, P i)
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hp⟩
  have hDense := dense_iUnion_interior_of_closed hQ hAll
  have hNear := hDense.open_subset_closure_inter (t := interior D) isOpen_interior
  have hsub : (⋃ i, interior (P i)) ⊆ D := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,interior_subset hi⟩
  have hApprox : D ⊆ closure (⋃ i, interior (P i)) := by
    have hIncl : (interior D ∩ ⋃ i, interior (Q i)) ⊆ ⋃ i, interior (P i) := by
      intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp.2
      cases i with
      | none => exact False.elim ((interior_subset hi : p ∉ interior D) hp.1)
      | some i => exact mem_iUnion.mpr ⟨i,hi⟩
    exact hclosure.trans ((closure_mono (hNear.trans (closure_mono hIncl))).trans_eq
      (closure_closure))
  have hb' : ∀ p ∈ ⋃ i, interior (P i), |partialV D f p| ≤ B := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hiD : P i ⊆ D := fun q hq => hcover ▸ mem_iUnion.mpr ⟨i,hq⟩
    have hUD : UniqueDiffWithinAt ℝ (P i) p :=
      uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    have he := fderivWithin_subset hiD hUD (hf.differentiableOn (by norm_num) _ (hsub hp))
    have hv : partialV (P i) f p = partialV D f p := by simp only [partialV,he]
    rw [← hv]
    exact hb i p (interior_subset hi)
  have hcont := (DoubleNull.contDiffOn_partialV (n := 1) hf hD).continuousOn.abs
  intro p hp
  exact ContinuousWithinAt.closure_le (hApprox hp)
    ((hcont.continuousWithinAt hp).mono hsub) continuousWithinAt_const hb'

/-- BNC-D, with the BN-05 development and the two first-order supplier
packages on the prescribed chart. The scalar order-zero row is obtained
by integration from the centre. The fixed-epsilon loss is monotone in
the inverse cone size. -/
theorem bncD (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C C_I : ℝ) (hC : 0 < C) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    ∀ (_hBG :
    ((IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωbg) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ωbg rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ωbg (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ωbg p / dV rbg p
      let logQ := fun p => Real.log (Ωbg p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ωbg p ∧ Ωbg p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φbg leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φbg II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rbg II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φbg II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rbg II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 rbg II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φbg II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rbg II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) rbg p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωbg p ∧ Ωbg p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ωbg p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ωbg q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ωbg q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))))),
    ∃ epsFam > 0, ∀ J : Set ℝ, IsCompact J → J.Nonempty → J ⊆ Ioo 0 epsFam →
    ∃ εa, IsLeast J εa ∧ ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let W := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let cut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) W
    let X := H ∘ cut
    let D := fun ε => kM uIn (uEps ε) (X ε)
    let P := fun i ε => bncdClosedPiece n Λ uIn vStar ε (X ε) i
    let Dbg := kM uIn (uEps εa) (H V0)
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let ΩB := paperChartLapse (Icc uIn (H V0)) G Ωbg
    let rB := paperChartField G rbg
    let φB := paperChartField G φbg
    ∀ Ω r φ : ℝ → ℝ × ℝ → ℝ,
      (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
        (∀ p ∈ D ε, p.1 < p.2 → 0 < r ε p) ∧
        (∀ u ∈ Icc uIn (uEps ε), r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
          partialV (D ε) (r ε) (u,u) = 1/2 ∧
          φ ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
        ∀ x ∈ Icc (uEps ε) (X ε),
          let T := BnChainE.bndTopData Dbg ΩB rB φB ε x
          Ω ε (uEps ε,x) = Real.exp T.2.1 ∧
          r ε (uEps ε,x) = T.1 ∧ φ ε (uEps ε,x) = T.2.2) →
    ∃ δ > 0,
      (∃ m > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
        m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        (δ ≤ p.2-p.1 → m*δ ≤ r ε p)) ∧
      let firstOrder := fun (i : Fin 6) (M : ℝ) =>
        ∀ ε ∈ J, ∀ p ∈ P i ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (P i ε) (r ε) p| + |partialV (P i ε) (φ ε) p| +
            |partialV (P i ε) (fun q => Real.log (Ω ε q)) p| ≤ M
      let H5 := ∃ M > 0, firstOrder 4 M
      let H6 := ∃ M > 0, firstOrder 5 M
      let rows := fun (i : Fin 6) (ε K : ℝ) =>
        ∀ p ∈ P i ε,
          |φ ε p| ≤ K ∧ K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ r ε p ≤ K ∧
          ∀ f ∈ [r ε, φ ε, (fun q => Real.log (Ω ε q)), Ω ε],
            (|partialU (P i ε) f p| + |partialV (P i ε) f p| ≤ K) ∧
            (δ ≤ p.2-p.1 →
              (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (P i ε))^[j] f) p| ≤ K) ∧
              (∀ j : ℕ, j ≤ 2 → |partialU (P i ε) ((partialV (P i ε))^[j] f) p| ≤ K))
      (H5 → H6 → ∃ K > 0,
        (∀ ε ∈ J, ∀ i : Fin 6, rows i ε K ∧
          (4 ≤ i.val → ∀ p ∈ P i ε,
            |((partialV (P i ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ K))) ∧
      MonotoneOn (fun x : ℝ => x^(20 : ℕ)) (Ici 0) ∧
      ∀ ε ∈ J, ∀ p ∈ D ε,
        (2 : ℝ)^(-(1/εa)) ≤ |uEps ε| ∧ |uEps ε| ≤ |p.1| ∧
        (|uEps ε|⁻¹)^(20 : ℕ) ≤ (2 : ℝ)^(20/εa) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UB,hUB,VB,hVB,source⟩ := FrontierORPH.bncdThm n hn Λ hΛ C C_I hC
  obtain ⟨UC,hUC,cover⟩ := bn10_covering_closed_range hn κ C hκ hC
  let U := min UB (min UC 1)
  refine ⟨U,lt_min hUB (lt_min hUC one_pos),VB,hVB,?_⟩
  intro uIn hu V0 hV Ωbg rbg φbg hBG
  have hu₁ : |uIn| < 1 := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).trans_le (by simp [U,min_le_iff])
  have huC : |uIn| ≤ UC := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le.trans (by simp [U,min_le_iff])
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hu₁)))
  obtain ⟨e,he,estimate⟩ := source uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩ V0 hV Ωbg rbg φbg hBG
  let cap := min e (min 1 (eps1 uIn))
  refine ⟨cap,lt_min he (lt_min one_pos hCap),?_⟩
  intro J hJ hNE hRange
  obtain ⟨εa,ha,vStar,hStar,estimateJ⟩ := estimate J hJ hNE
    (fun ε hε => ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩)
  refine ⟨εa,ha,vStar,hStar,?_⟩
  intro H W cut X D P Dbg G ΩB rB φB Ω r φ hInput
  obtain ⟨δ,hδ,hrad,_,hRows⟩ := estimateJ Ω r φ hInput
  have hn1 : 1 ≤ n := by omega
  have hMono : StrictMono H := (bnc01_common_smooth hn1 hStar.2).2.1
  have hTime (ε : ℝ) (hε : ε ∈ J) : uEps ε ∈ Ioo uIn 0 :=
    (bn01_between_iff hu.2 (by linarith [neg_abs_le uIn]) (hRange hε).1).mpr
      ((hRange hε).2.trans_le (by simp [cap,min_le_iff]))
  have hCutRange (ε : ℝ) (hε : ε ∈ J) : cut ε ∈ Ioc 0 V0 := by
    have ht := hTime ε hε
    have hp : ε ∈ Ioc (0 : ℝ) (min 1 (eps1 uIn)) :=
      ⟨(hRange hε).1,(hRange hε).2.le.trans (min_le_right _ _)⟩
    have hT := (cover huC hu.2 hV.1 Ωbg rbg φbg hBG ε hp).1
    let k := min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))
    have hk : 0 < k := mul_pos (lt_min one_pos (by positivity))
      (Real.rpow_pos_of_pos (by norm_num) _)
    have hW := bn10_canonical_width (n := n) hκ hC hV.1
    obtain ⟨hFull,_,hF,_,_,_⟩ := bncdCH_full_outgoing_integral hn hΛ hu.2 hV.1
      hBG.1 hBG.2.2.1 (show uEps ε ∈ Ico uIn 0 from ⟨ht.1.le,ht.2⟩)
    have hCT : ContDiffOn ℝ 1 (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) :=
      ((hFull.contDiffOn.mono (Icc_subset_Icc_left (b0Vchart_neg (n := n) ht.2).le)).of_le
        (by norm_num)).congr hF.symm
    have hCut := bn04_cutoff_geometry hV.1 hk (hW.1.trans hW.2.1)
      hW.2.2.2.le hCT (by simp [bnTildeV]) (fun V hV' => (hT V hV').1) (R := id)
      contDiffOn_id (by simp)
      (fun y hy => by rw [(hasDerivWithinAt_id y (Icc 0 V0)).derivWithin
        (uniqueDiffOn_Icc hV.1 y hy)]; exact one_pos)
    exact ⟨hCut.1.1,hCut.1.2.le⟩
  have hεa : 0 < εa := (hRange ha.1).1
  have hGeom (ε : ℝ) (hε : ε ∈ J) : uEps ε < X ε ∧ X ε ≤ H V0 := by
    have hLt : uEps ε ≤ vStar :=
      (bn01_strictAntiOn.antitoneOn hεa (hRange hε).1 (ha.2 hε)).trans hStar.1.le
    have hStart := bnc01_common_centre hn1 hStar.2 hLt
    rw [← hStart]
    exact ⟨hMono ((b0Vchart_neg (hTime ε hε).2).trans (hCutRange ε hε).1),
      hMono.monotone (hCutRange ε hε).2⟩
  obtain ⟨εb,hb⟩ := hJ.exists_isGreatest hNE
  have hfactor := bncD_fixed_factors (εb := εb) hεa
  refine ⟨δ,hδ,hrad,?_,?_,?_⟩
  · intro h5 h6
    obtain ⟨B,hB,hBounds⟩ := hRows h5 h6
    let L := max 0 (H V0-uIn)
    let Dcentre := Icc uIn (uEps εa)
    have hcentreContinuous : ContinuousOn
        (fun p : ℝ × ℝ => (1-p.1)*phiCenterLog (b0c n) p.2) (J ×ˢ Dcentre) :=
      (continuous_const.continuousOn.sub continuous_fst.continuousOn).mul
        (continuousOn_const.mul ((continuous_snd.neg.continuousOn).log
          (fun p hp => (neg_pos.mpr ((show p.2 ≤ uEps εa from hp.2.2).trans_lt
            (uEps_neg hεa))).ne')))
    obtain ⟨M,hM⟩ := (hJ.prod isCompact_Icc).exists_bound_of_continuousOn hcentreContinuous
    let K := max B (M+B*L)
    have hBK : B ≤ K := le_max_left _ _
    have hK : 0 < K := hB.trans_le hBK
    refine ⟨K,hK,?_⟩
    intro ε hε i
    have hs := (hInput ε hε).1
    have hClosed := bncdThm_canonical_pieces (a := uIn) (X := X ε) hn hΛ hStar.2
      (show ε ∈ Ioo (0 : ℝ) 1 from ⟨(hRange hε).1,(hRange hε).2.trans_le (by simp [cap,min_le_iff])⟩)
    have hAmbient : ∀ p ∈ D ε, |partialV (D ε) (φ ε) p| ≤ B :=
      outgoing_bound_of_piece_cover hClosed.1 hClosed.2.1
        (Cext206.bn17_mem_closure_interior (hTime ε hε).1 (hGeom ε hε).1)
        (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1
        (fun i p hp => le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (((hBounds ε hε i).1 p hp).2.2.2 _ (by simp)).1)
    refine ⟨?_,fun hi p hp => ((hBounds ε hε i).2 hi p hp).trans hBK⟩
    intro p hp
    have hD : p ∈ D ε := hp.1
    have hTimeBound : p.1 ≤ uEps εa := hD.2.1.trans
      (bn01_strictAntiOn.antitoneOn hεa (hRange hε).1 (ha.2 hε))
    have hCenterValue : |φ ε (p.1,p.1)| ≤ M := by
      rw [((hInput ε hε).2.2.1 p.1 ⟨hD.1,hD.2.1⟩).2.2.2]
      simpa only [Real.norm_eq_abs] using hM (ε,p.1) ⟨hε,hD.1,hTimeBound⟩
    have hLength : p.2-p.1 ≤ L :=
      (sub_le_sub (hD.2.2.2.trans (hGeom ε hε).2) hD.1).trans (le_max_right _ _)
    have hValue := bncdZ_scalar_bound (u := p.1) (ξ := p.2)
      (hs.2.2.2.2.1.of_le (by norm_num)) hD.2.2.1 hLength
      hB.le hCenterValue (fun x hx => ⟨hD.1,hD.2.1,hx.1,hx.2.trans hD.2.2.2⟩)
      (fun x hx => hAmbient (p.1,x) ⟨hD.1,hD.2.1,hx.1,hx.2.trans hD.2.2.2⟩)
    obtain ⟨hLo,hHi,hR,hDeriv⟩ := (hBounds ε hε i).1 p hp
    refine ⟨hValue.trans (le_max_right _ _),((inv_le_inv₀ hK hB).mpr hBK).trans hLo,
      hHi.trans hBK,hR.trans hBK,?_⟩
    intro f hf
    obtain ⟨hFirst,hHigher⟩ := hDeriv f hf
    exact ⟨hFirst.trans hBK,fun haway =>
      ⟨fun j hj hj' => ((hHigher haway).1 j hj hj').trans hBK,
        fun j hj => ((hHigher haway).2 j hj).trans hBK⟩⟩
  · intro x hx y _ hxy
    exact pow_le_pow_left₀ hx hxy _
  · intro ε hε p hp
    have hWindow : ε ∈ Icc εa εb := ⟨ha.2 hε,hb.2 hε⟩
    have hNeg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg (hRange hε).1)
    refine ⟨(bn01_lower_bound (e2 := εb) hεa).2 ε hWindow,?_,?_⟩
    · rw [abs_of_neg (uEps_neg (hRange hε).1),abs_of_neg hNeg]
      exact neg_le_neg hp.2.1
    · rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg (abs_nonneg _)]
      exact (hfactor.2 ε hWindow).1

end CriticalCollapse.FrontierBNC
