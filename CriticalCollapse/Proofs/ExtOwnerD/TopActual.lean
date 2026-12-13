module

public import CriticalCollapse.Proofs.ExtOwnerD.ActualResidual
public import CriticalCollapse.Proofs.ExtOwnerD.TopQuotient
public import CriticalCollapse.Proofs.ExtOwnerD.RemainderJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set MeasureTheory

/-- Graph node P52P-N: the actual top
renormalized scalar has an O(V) bound on each compact characteristic
rectangle and its full Q4 extends jointly continuously to zero on B.
The only outgoing input is L1 at j=k. The residual is derived internally. -/
theorem p52pN_top {k : ℕ} {Λ a b T β C_L : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω2 r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p)
    (hL1 : ∀ V ∈ Icc 0 T,
      |scalarRemainderJet k (Icc a b ×ˢ Icc 0 T) φ k (b,V)| ≤
        C_L*V*|b|^(((k:ℝ)+1)*β)) :
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |scalarRemainderJet k (Icc a b ×ˢ Icc 0 T) φ k p| ≤ C*p.2) ∧
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < p.2 →
        Q p=((∫ t in (0:ℝ)..p.2, (scalarRemainderJet k (Icc a b ×ˢ Icc 0 T) φ k (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2,
            |s|⁻¹*(scalarRemainderJet k (Icc a b ×ˢ Icc 0 T) φ k (s,t))^2))/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  let I := Icc a b
  let J := Icc 0 T
  let D := I ×ˢ J
  let n := k-1
  have hn : n+1=k := by dsimp [n]; have := hs.1; omega
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have hact := p52pN_actualTopResidual ordConnected_Icc ordConnected_Icc hIn hJn h0 hs hrpos hn.le
  dsimp only at hact
  rw [hn] at hact
  obtain ⟨hgc,hgu,heq,hF0,FV,hFV⟩ := hact
  let g := scalarRemainderJet k D φ k
  let gU := fun p => Cm232.mixedV I D k φ p-Cm232.mixedV I D k φ (p.1,0)
  let F := fun p => topScalarRemainder I D r φ n p-topScalarRemainder I D r φ n (p.1,0)+
    (partialU D r (p.1,0)/r (p.1,0)-partialU D r p/r p)*((partialV D)^[k] φ) (p.1,0)
  have hgeq := scalarRemainderJet_top k D φ
  have hgd : ∀ u ∈ I, ∀ V ∈ J,
      HasDerivWithinAt (fun s => g (s,V)) (gU (u,V)) I u := by
    intro u hu V hV
    exact (hgu (u,V) ⟨hu,hV⟩).congr
      (fun s hs => hgeq (s,V)) (hgeq (u,V))
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hru : ∀ u ∈ I, ∀ V ∈ J,
      HasDerivWithinAt (fun s => r (s,V)) (partialU D r (u,V)) I u := by
    intro u hu V hV
    exact Calc.hasDerivWithinAt_slice_partialU hV (hr1.differentiableOn one_ne_zero (u,V) ⟨hu,hV⟩)
  apply p52pN_topQ4_of_transport (r := r) (rU := partialU D r) (g := g) (gU := gU) (F := F) (FV := FV) hab hb hT
    (show 0 ≤ C_L*|b|^(((k:ℝ)+1)*β) by positivity) hw hwp
    hr1.continuousOn hrpos (hgc.congr (fun p hp => hgeq p)) hFV.2.1 hF0
    (fun u hu V hV => hFV.2.2 (u,V) ⟨hu,hV⟩) hru hgd
  · intro p hp
    dsimp only [g,gU,F]
    rw [hgeq p]
    exact heq p hp
  · intro V hV
    exact (hL1 V hV).trans_eq (by ring)

end CriticalCollapse.ExtOwnerD
