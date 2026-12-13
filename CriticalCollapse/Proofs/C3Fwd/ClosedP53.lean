module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyPsi

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289

/-- Graph node P53G-DPRE (P52-GAPS L190–204): D1–D3 and DF on every
closed bootstrap subrectangle of the actual family. The coefficient and
thresholds precede all difference exponents, domains and family members.
All predecessors are supplied by the proved family DPRE theorem. -/
theorem p53gDpre
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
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
  exact ExtOwnerB.exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH

/-- Graph node P53G-PSI (P52-GAPS L206–217): PSI-prime with its
integrating-factor identity, zero outgoing trace and radius lower bound.
The coefficient precedes both bootstrap exponents and all family members.
All predecessor estimates are instantiated by the actual-family proof. -/
theorem p53gPsi (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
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
  exact ExtOwnerC.p53gPsi n k hn hk Λ κ C_H hΛ hκ hCH

end CriticalCollapse.C3Fwd
