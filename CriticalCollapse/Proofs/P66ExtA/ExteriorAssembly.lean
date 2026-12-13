module

public import CriticalCollapse.Proofs.P66ExtA.BondiExterior
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Source Bondi coordinates (TeX L.859–860, L.895–898): the j-th
within-radius derivative of a field, using the actual inverse of the
radius on the fixed-u slice and its actual radial image as domain. -/
noncomputable def exteriorBondiRadialAt (D : Set (ℝ × ℝ))
    (r f : ℝ × ℝ → ℝ) (j : ℕ) (u ρ : ℝ) : ℝ :=
  let I := BondiConv2.fixedUSlice D u
  let R := fun v => r (u,v)
  let V := Function.invFunOn R I
  iteratedDerivWithin j (fun x => f (u,V x)) (R '' I) ρ

/-- Graph node P:exterior-region-epsilon-proposition (TeX L.2785–2849):
assemble all displayed size, Bondi C3, six Bondi C2 difference families
and equal-radius incoming C2 clauses on a fixed admissible cone. Each
supplier is explicit; each source constant precedes epsilon. This is a
conditional estimate assembly. The actual Definition 6.2 family and the
original eta/cone/threshold choices remain source-instance obligations. -/
theorem exteriorRegionEpsilonProposition_assembly_of_inputs
    {a q α η Λ VSharp εS εB εD εI CS CB CD CI : ℝ}
    (hεS : 0 < εS) (hεB : 0 < εB) (hεD : 0 < εD) (hεI : 0 < εI)
    (hCS : 0 < CS) (hCB : 0 < CB) (hCD : 0 < CD) (hCI : 0 < CI)
    {b width : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hCommonRectangle : ∀ ε ∈ Ioo 0 εS,
      a < b ε ∧ b ε < 0 ∧ 0 < width ε ∧ VSharp ≤ width ε ∧
      exteriorRectangle a (b ε) (width ε) ⊆ D ε ∧ exteriorRectangle a (b ε) VSharp ⊆ Dbg)
    (hExtraCommutation : ∀ ε ∈ Ioo 0 εS,
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        |(r ε) p + p.1/2| ≤ CS * |p.1| ^ (q+2) ∧
        |partialU (D ε) (r ε) p + 1/2| ≤ CS * |p.1| ^ (q+1) ∧
        CS⁻¹ * |p.1| ^ (q+2) ≤ partialV (D ε) (r ε) p ∧
        partialV (D ε) (r ε) p ≤ CS * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV (D ε))^[i] (r ε)) p| ≤
          CS * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        CS⁻¹ * |p.1| ^ q ≤ (Ω ε) p ∧ (Ω ε) p ≤ CS * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (fun p => Real.log ((Ω ε) p))) p| ≤
            CS * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (φ ε)) p| ≤
            CS * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (D ε) (φ ε) p| ≤ CS * |p.1| ^ (-1 : ℝ))
    (hBondiC3 : ∀ ε ∈ Ioo 0 εB,
      let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let G := Gt36.bondiGammabar Q (r ε)
      let N := partialU Q (φ ε)
      (∀ u ∈ Icc a (b ε),
        let J := (fun v => r ε (u,v)) '' BondiConv2.fixedUSlice Q u
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) Γ 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) G 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) (φ ε) 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) N 0 u) J) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        CB⁻¹*|p.1|^(-2 : ℝ) ≤ Γ p ∧ Γ p ≤ CB*|p.1|^(-2 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) Γ j p.1 (r ε p)| ≤ CB*|p.1|^(-2-(j : ℝ))) ∧
        |G p| ≤ CB ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        |N p| ≤ CB*|p.1|^(-1 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) N j p.1 (r ε p)| ≤ CB*|p.1|^(-1-(j : ℝ))))
    (hC1Differences : ∀ ε ∈ Ioo 0 εD,
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        |r ε p-rbg p| ≤ CD*ε*|p.1|^(q+2-2*η) ∧
        |partialU (D ε) (r ε) p-partialU Dbg rbg p| ≤
          CD*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        |partialU (D ε) (φ ε) p-(1-ε)*partialU Dbg φbg p| ≤ CD*ε*|p.1|^(1-α-2*η) ∧
        |partialV (D ε) (φ ε) p-(1-ε)*partialV Dbg φbg p| ≤ CD*ε*|p.1|^(q+1-2*η))
    (hBondiC2Differences : ∀ ε ∈ Ioo 0 εD,
      let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let Γ₀ := Gt36.bondiGamma Dbg Ωbg rbg
      let G := Gt36.bondiGammabar Q (r ε)
      let G₀ := Gt36.bondiGammabar Dbg rbg
      let N := partialU Q (φ ε)
      let N₀ := partialU Dbg φbg
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        (∀ i ≤ 2,
          |exteriorBondiRadialAt Q (r ε) Γ i p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg Γ₀ i p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-(i : ℝ)-2*η)) ∧
        |G p-G₀ p| ≤ CD*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg G₀ j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)-
            (1-ε)*exteriorBondiRadialAt Dbg rbg φbg j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        |N p-(1-ε)*N₀ p| ≤ CD*ε*|p.1|^(1-α-2*η) ∧
        |exteriorBondiRadialAt Q (r ε) N 1 p.1 (r ε p)-
          (1-ε)*exteriorBondiRadialAt Dbg rbg N₀ 1 p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-2*η))
    (hCInConvergence : ∀ ε ∈ Ioo 0 εI,
      (∀ w ∈ Icc 0 VSharp, ∃ v, (a,v) ∈ Dbg ∧ r ε (a,w) = rbg (a,v)) ∧
      (∀ w v, w ∈ Icc 0 VSharp → (a,v) ∈ Dbg → r ε (a,w) = rbg (a,v) →
        ∀ i ≤ 2,
          |exteriorBondiRadialAt (D ε) (r ε) (φ ε) i a (r ε (a,w))-
            exteriorBondiRadialAt Dbg rbg φbg i a (r ε (a,w))| ≤ CI*ε)) :
    ∃ C_S > 0, ∃ C_B > 0, ∃ C_D > 0, ∃ C_I > 0, ∃ ε₀ > 0,
      ∀ ε ∈ Ioo 0 ε₀,
      (a < b ε ∧ b ε < 0 ∧ 0 < width ε ∧ VSharp ≤ width ε ∧
      exteriorRectangle a (b ε) (width ε) ⊆ D ε ∧ exteriorRectangle a (b ε) VSharp ⊆ Dbg) ∧
      (IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        |(r ε) p + p.1/2| ≤ C_S * |p.1| ^ (q+2) ∧
        |partialU (D ε) (r ε) p + 1/2| ≤ C_S * |p.1| ^ (q+1) ∧
        C_S⁻¹ * |p.1| ^ (q+2) ≤ partialV (D ε) (r ε) p ∧
        partialV (D ε) (r ε) p ≤ C_S * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV (D ε))^[i] (r ε)) p| ≤
          C_S * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C_S⁻¹ * |p.1| ^ q ≤ (Ω ε) p ∧ (Ω ε) p ≤ C_S * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (fun p => Real.log ((Ω ε) p))) p| ≤
            C_S * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (φ ε)) p| ≤
            C_S * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (D ε) (φ ε) p| ≤ C_S * |p.1| ^ (-1 : ℝ)) ∧
      (let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let G := Gt36.bondiGammabar Q (r ε)
      let N := partialU Q (φ ε)
      (∀ u ∈ Icc a (b ε),
        let J := (fun v => r ε (u,v)) '' BondiConv2.fixedUSlice Q u
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) Γ 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) G 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) (φ ε) 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) N 0 u) J) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        C_B⁻¹*|p.1|^(-2 : ℝ) ≤ Γ p ∧ Γ p ≤ C_B*|p.1|^(-2 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) Γ j p.1 (r ε p)| ≤ C_B*|p.1|^(-2-(j : ℝ))) ∧
        |G p| ≤ C_B ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)| ≤ C_B*|p.1|^(-(j : ℝ))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)| ≤ C_B*|p.1|^(-(j : ℝ))) ∧
        |N p| ≤ C_B*|p.1|^(-1 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) N j p.1 (r ε p)| ≤ C_B*|p.1|^(-1-(j : ℝ)))) ∧
      (∀ p ∈ exteriorRectangle a (b ε) VSharp,
        |r ε p-rbg p| ≤ C_D*ε*|p.1|^(q+2-2*η) ∧
        |partialU (D ε) (r ε) p-partialU Dbg rbg p| ≤
          C_D*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        |partialU (D ε) (φ ε) p-(1-ε)*partialU Dbg φbg p| ≤ C_D*ε*|p.1|^(1-α-2*η) ∧
        |partialV (D ε) (φ ε) p-(1-ε)*partialV Dbg φbg p| ≤ C_D*ε*|p.1|^(q+1-2*η)) ∧
      (let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let Γ₀ := Gt36.bondiGamma Dbg Ωbg rbg
      let G := Gt36.bondiGammabar Q (r ε)
      let G₀ := Gt36.bondiGammabar Dbg rbg
      let N := partialU Q (φ ε)
      let N₀ := partialU Dbg φbg
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        (∀ i ≤ 2,
          |exteriorBondiRadialAt Q (r ε) Γ i p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg Γ₀ i p.1 (rbg p)| ≤ C_D*ε*|p.1|^(-2-(i : ℝ)-2*η)) ∧
        |G p-G₀ p| ≤ C_D*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg G₀ j p.1 (rbg p)| ≤ C_D*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)-
            (1-ε)*exteriorBondiRadialAt Dbg rbg φbg j p.1 (rbg p)| ≤ C_D*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        |N p-(1-ε)*N₀ p| ≤ C_D*ε*|p.1|^(1-α-2*η) ∧
        |exteriorBondiRadialAt Q (r ε) N 1 p.1 (r ε p)-
          (1-ε)*exteriorBondiRadialAt Dbg rbg N₀ 1 p.1 (rbg p)| ≤ C_D*ε*|p.1|^(-2-2*η)) ∧
      ((∀ w ∈ Icc 0 VSharp, ∃ v, (a,v) ∈ Dbg ∧ r ε (a,w) = rbg (a,v)) ∧
      (∀ w v, w ∈ Icc 0 VSharp → (a,v) ∈ Dbg → r ε (a,w) = rbg (a,v) →
        ∀ i ≤ 2,
          |exteriorBondiRadialAt (D ε) (r ε) (φ ε) i a (r ε (a,w))-
            exteriorBondiRadialAt Dbg rbg φbg i a (r ε (a,w))| ≤ C_I*ε)) := by
  refine ⟨CS,hCS,CB,hCB,CD,hCD,CI,hCI,min εS (min εB (min εD εI)),
    lt_min hεS (lt_min hεB (lt_min hεD hεI)),?_⟩
  intro ε hε
  have hs : ε ∈ Ioo 0 εS := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hb : ε ∈ Ioo 0 εB := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hd : ε ∈ Ioo 0 εD := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hi : ε ∈ Ioo 0 εI := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  exact ⟨hCommonRectangle ε hs,hExtraCommutation ε hs,hBondiC3 ε hb,
    hC1Differences ε hd,hBondiC2Differences ε hd,hCInConvergence ε hi⟩

end CriticalCollapse.P66ExtA
