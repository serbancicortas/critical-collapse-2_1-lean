module

public import CriticalCollapse.Proofs.C3Fwd.ClosedP53
public import CriticalCollapse.Proofs.C3Fwd.ClosedTop
public import CriticalCollapse.Proofs.P52gData3.Parameters

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289

/-- Graph node P53G-DPRE (P52-GAPS L190–243; manuscript L1488):
source-normalized export with kappa fixed to kappa_(Lambda,n). Thus the
estimate coefficient depends only on n, |Lambda|, k and C_H, exactly as
in the graph constant scope; it precedes all free exponent choices and
all auxiliary/domain parameters. The general-kappa theorem is retained
as an analytic generalization. -/
theorem p53gDpre_source
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := P52gData.datarKappa n Λ
    let w := Elem.b0c n^2+1
    ∃ U V C : ℝ, 0 < U ∧ 0 < V ∧ 1 ≤ C ∧ U ≤ 1/2 ∧ V ≤ 1 ∧
      ∀ uIn T : ℝ, |uIn| ≤ U → uIn < 0 → 0 < T → T ≤ V →
      ∀ B : ExteriorBackground k n Λ κ C_H uIn,
      ∀ F : ExteriorAuxiliaryFamily B T,
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      ∀ χ η₁ η₂ : ℝ, η₁ ≤ η₂ → η₂ ≤ w+η₁ →
      let D := exteriorAux uIn ε T
      let R := fun p => F.radius δ p-F.radius ε p
      let L := fun p => F.lapse δ p-F.lapse ε p
      (∀ u ∈ Icc a (-ε), ∀ W ∈ Icc 0 t, ∀ j ≤ k-1,
        |((partialV D)^[j+1] R) (u,W)| ≤ ε^χ*W*|u|^(((j:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[j] (fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p))) (u,W)| ≤
          ε^χ*W*|u|^((j:ℝ)*w+η₂)) →
      ∀ u ∈ Icc a (-ε), ∀ W ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV D)^[i] R) (u,W)| ≤ C*ε^χ*W^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] L) (u,W)| ≤ C*ε^χ*W*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
        |Cm232.mixedV (Icc uIn (-ε)) D i R (u,W)| ≤
          C*ε^χ*W^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
        |((partialV D)^[i] (Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε))) (u,W)| ≤
          C*ε^χ*W*|u|^(((i:ℝ)+1)*w+η₁-1) := by
  dsimp only
  exact p53gDpre n k hn hk Λ (P52gData.datarKappa n Λ) C_H hΛ
    (P52gData.datarKappa_pos hn hΛ) hCH

/-- Graph node P53G-PSI (P52-GAPS L190–243; manuscript L1488):
source-normalized export with kappa fixed to kappa_(Lambda,n). Thus the
estimate coefficient depends only on n, |Lambda|, k and C_H, exactly as
in the graph constant scope; it precedes all free exponent choices and
all auxiliary/domain parameters. The general-kappa theorem is retained
as an analytic generalization. -/
theorem p53gPsi_source (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := P52gData.datarKappa n Λ
    ∃ C : ℝ, 0 < C ∧ ∀ δ₁ δ₂ : ℝ,
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a T : ℝ, |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ε : ℝ, 0 < ε → ε < -a →
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let g := fun p => ((partialV D)^[k] (F.scalar ε)) p-((partialV B.domain)^[k] B.scalar) (p.1,0)
    (∀ p ∈ D, |g p| ≤ C*p.2*|p.1|^((k:ℝ)*w+δ₁)) ∧
    (∀ p ∈ D,
      (2/Real.sqrt (F.radius ε p))*derivWithin
        (fun u => Real.sqrt (F.radius ε (u,p.2))*g (u,p.2)) (Icc a (-ε)) p.1 =
      2*derivWithin (fun u => g (u,p.2)) (Icc a (-ε)) p.1+
        (partialU D (F.radius ε) p/F.radius ε p)*g p) ∧
    (∀ V ∈ Icc 0 T, g (-ε,V) = 0) ∧
    (∀ p ∈ D, |p.1|/4 ≤ F.radius ε p) := by
  dsimp only
  exact p53gPsi n k hn hk Λ (P52gData.datarKappa n Λ) C_H hΛ
    (P52gData.datarKappa_pos hn hΛ) hCH

/-- Graph node P53G-DTOP (P52-GAPS L190–243; manuscript L1488):
source-normalized export with kappa fixed to kappa_(Lambda,n). Thus the
estimate coefficient depends only on n, |Lambda|, k and C_H, exactly as
in the graph constant scope; it precedes all free exponent choices and
all auxiliary/domain parameters. The general-kappa theorem is retained
as an analytic generalization. -/
theorem p53gDtop_source
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := P52gData.datarKappa n Λ
    ∃ C : ℝ, 0 < C ∧ ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₃ → η₃ < η₁ → η₁ < η₂ → η₂ < η₄ → η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    ∀ p ∈ D,
      |((partialV D)^[k] (fun q => F.scalar δ q-F.scalar ε q)) p| ≤
        C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) := by
  dsimp only
  exact p53gDtop n k hn hk Λ (P52gData.datarKappa n Λ) C_H hΛ
    (P52gData.datarKappa_pos hn hΛ) hCH

/-- Graph node P53G-DHO (P52-GAPS L190–243; manuscript L1488):
source-normalized export with kappa fixed to kappa_(Lambda,n). Thus the
estimate coefficient depends only on n, |Lambda|, k and C_H, exactly as
in the graph constant scope; it precedes all free exponent choices and
all auxiliary/domain parameters. The general-kappa theorem is retained
as an analytic generalization. -/
theorem p53gDho_source
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := P52gData.datarKappa n Λ
    ∃ C : ℝ, 0 < C ∧ ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₃ → η₃ < η₁ → η₁ < η₂ → η₂ < η₄ → η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let I := Icc a (-ε)
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let L := fun p => F.lapse δ p-F.lapse ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    ∀ p ∈ D,
      |((partialV D)^[k] ℓ) p| ≤ C*ε^χ*|p.1|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k+1] (fun q => F.radius δ q-F.radius ε q)) p| ≤
        C*ε^χ*|p.1|^(((k:ℝ)+1)*w+1-χ) ∧
      |(∑ j ∈ Finset.range k, (Nat.choose (k-1) j:ℝ)*
        (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
         Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
        (Λ/2)*((partialV D)^[k-1] L) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) := by
  dsimp only
  exact p53gDho n k hn hk Λ (P52gData.datarKappa n Λ) C_H hΛ
    (P52gData.datarKappa_pos hn hΛ) hCH

end CriticalCollapse.C3Fwd
