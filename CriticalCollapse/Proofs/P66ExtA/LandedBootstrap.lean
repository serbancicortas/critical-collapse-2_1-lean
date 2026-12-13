module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralExterior
public import CriticalCollapse.Proofs.Rm267.RootR
public import CriticalCollapse.Proofs.P66ExtA.Size

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212 P5a288
set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP L124–168,L186–361): apply the LANDED P52P theorem at
k=2 after constructing a maximal development from the characteristic
data. The complete source B and L1–L5 data conditions are explicit
instance obligations; no P52P predecessor hypothesis remains. The full
E/A/P1–P5/BS3/N and compact renormalized-jet output is retained directly,
together with all three attained data and strict radius positivity.
The constants are chosen before endpoints, widths, data and epsilon.
The actual STRIP2-G/TRANS/CORNER/B registration is not asserted here. -/
theorem exteriorRegionEpsilonProposition_generalizedAuxBootstrap_from_landed_p52p
    (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hΛ : Λ < 0) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ C_P U : ℝ, 0 < C_P ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ),
    RectangleData 2 a b 0 T XB XL → b < 0 → |a| ≤ U → T ≤ 1 →
    let Dev := BackwardDevelopment 2 Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2)
    (∀ m : Dev, IsMaximalBackwardDevelopment m →
      let D := m.domain
      let Ω := m.lapse
      let r := m.radius
      let φ := m.scalar
      let c := fun j u => ((partialV D)^[j] φ) (u,0)
      let ψ := fun p => φ p-Ren227.taylorVPart 2 c 0 p
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 2+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) ∧
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(2+1-j)*|b|^(((2:ℝ)+1)*β)) ∧
    (∀ V ∈ Icc 0 T, ∀ i ≤ 2-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) ∧
    (∀ V ∈ Icc 0 T, ∀ i ≤ 2-1,
      |((partialV D)^[i+1] r) (b,V)-((partialV D)^[i+1] r) (b,0)| ≤
        C_L*V*|b|^(((i:ℝ)+2)*β+1)) ∧
    (∀ V ∈ Icc 0 T, |((partialV D)^[2] (fun p => Real.log (Ω p))) (b,V)| ≤ C_L*|b|^((2:ℝ)*β))) →
    ∃ m : Dev,
      let D := m.domain
      let Ω := m.lapse
      let r := m.radius
      let φ := m.scalar
      let c := fun j u => ((partialV D)^[j] φ) (u,0)
      let ψ := fun p => φ p-Ren227.taylorVPart 2 c 0 p
      (    (IsMaximalBackwardDevelopment m ∧ D=kR a b 0 T ∧
        IsDoubleNullSolution 2 Λ (kR a b 0 T) Ω r φ ∧
        ∀ p ∈ kR a b 0 T, 0 < Ω p) ∧
      (∀ p ∈ D, ∀ i ≤ 2-1,
        |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
        P5a288.exteriorFluxU D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
        P5a288.exteriorEnergyV D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) ∧
      (∀ p ∈ D,
        ((2*C_H)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
          partialV D r p ≤ 2*C_H*|p.1|^(β+1)) ∧
        ((2*C_H)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*C_H*|p.1|) ∧
        ((2*C_H)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*C_H) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 2+1 → |((partialV D)^[m] r) p| ≤ C_P*|p.1|^((m:ℝ)*β+1)) ∧
        (∀ i ≤ 2-1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
          C_P*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
        ((2*C_H)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*C_H*|p.1|^(β-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        |partialU D φ p| ≤ C_P*|p.1|⁻¹ ∧
        (∀ i ≤ 2-1, |partialU D ((partialV D)^[i] φ) p-
            partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
        (∀ i ≤ 2-1, |partialU D ((partialV D)^[i] r) p-
            partialU D ((partialV D)^[i] r) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β))) ∧
      (∀ G : Set (ℝ × ℝ), IsBPast (kR a b 0 T) G → G ⊆ D →
        (∀ p ∈ G, ∀ i ≤ 2-1,
          |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
            p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
          |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
            p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
          P5a288.exteriorFluxU D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
          P5a288.exteriorEnergyV D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) →
        ∀ p ∈ G, (2*C_H)⁻¹*|b| ≤ r p ∧
          (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D r p ∧ Ω p ≤ 2*C_H) ∧
      (∀ i ≤ 2-1,
        ContinuousOn (P5a288.exteriorQ1 D D r r β δ₁ i) D ∧
        ContinuousOn (P5a288.exteriorQ2 D D Ω Ω β δ₂ i) D ∧
        ContinuousOn (P5a288.exteriorQ3 D ψ b β i) D ∧
        ContinuousOn (P5a288.exteriorQ4 D ψ b β i) D) ∧
      (∀ p ∈ D, ∃ C : ℝ, 0 < C ∧
        ∀ q ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV D)^[2] ψ) q| ≤ C*q.2)) ∧
      EqOn Ω (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 T) ∧
      EqOn r (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 T) ∧
      EqOn φ (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 T) ∧
      (∀ p ∈ kR a b 0 T, 0 < r p) := by
  obtain ⟨CP,U,hCP,hU,hU1,hP⟩ := ExtOwnerD.p52p 2 Λ β δ₁ δ₂ C_H C_L
    (by omega) hΛ hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  refine ⟨CP,U,hCP,hU,hU1,?_⟩
  intro a b T XB XL hData hb haU hT1
  dsimp only
  intro hInputs
  obtain ⟨d,hmax,_,_⟩ := Rm267.gtContR_of_data hData hΛ
  obtain ⟨hB,hL1,hL2,hL3,hL5⟩ := hInputs d hmax
  have hAll := hP a b T _ _ _ hData.u_lt hb haU hData.xi_lt hT1 d hmax hB hL1 hL2 hL3 hL5
  refine ⟨d,hAll,d.data.1,d.data.2.1,d.data.2.2,?_⟩
  intro p hp
  have hpD : p ∈ d.domain := by rw [hAll.1.2.1]; exact hp
  have hr := (hAll.2.2.1 p hpD).2.1.1
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  exact (mul_pos (inv_pos.mpr (by positivity)) hx).trans_le hr

end CriticalCollapse.P66ExtA
