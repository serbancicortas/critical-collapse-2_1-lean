module

public import CriticalCollapse.Proofs.RrChainD.StripSourceUniqueness
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.RrChainC.StripSourceDispersion

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Elem NCData Rrx294

/-- STRIP2-B (STRIP2-CLOSE §2). The dispersion estimates transfer to
every positive-radius strip solution with the same two complete source
characteristic traces. Both boundaries include the lapse, radius, and
scalar. The proof uses the characteristic uniqueness theorem. -/
theorem strip2B_forSameCharacteristicData {n : ℕ} {Λ c η A m C uIn t V : ℝ}
    {gEnd rVEnd : ℝ → ℝ} {Ω r φ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hV : V < 0) :
    let S := strip2 uIn t V
    let ψ₀ := stripPsi t V φ₀
    let ψ := stripPsi t V φ
    let γ₀ := fun p => Ω₀ p/partialV S r₀ p
    let γ := fun p => Ω p/partialV S r p
    IsDoubleNullSolution 3 Λ S Ω₀ r₀ φ₀ →
    (∀ p ∈ S,
      0 < r₀ p ∧ 0 < γ₀ p ∧ 0 < partialV S r₀ p ∧
      ((∫ w in V..p.2, (partialV S ψ₀ (p.1,w))^2) +
        (∫ s in p.1..t, ∫ w in V..p.2, |s|⁻¹*(partialV S ψ₀ (s,w))^2) ≤
        C*|p.1|^(2+(4*(n:ℝ)-1)/(8*(n:ℝ)^2)-2*η)) ∧
      ((∫ s in p.1..t, |s|^(c^2)*(partialU S ψ₀ (s,p.2))^2) ≤
        C*|p.1|^((5*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*η)) ∧
      abs (|p.1|^A/γ₀ p-stripInvGammaWeight Λ A t gEnd p) ≤
        C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(A+2)) ∧
      |partialV S r₀ p-stripDvRA Λ A t gEnd rVEnd p| ≤
        C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(A+2))) →
    IsDoubleNullSolution 3 Λ S Ω r φ →
    (∀ p ∈ S, 0 < r p) →
    (∀ w ∈ Icc V 0, Ω (t,w) = Ω₀ (t,w) ∧ r (t,w) = r₀ (t,w) ∧ φ (t,w) = φ₀ (t,w)) →
    (∀ u ∈ Icc uIn t, Ω (u,V) = Ω₀ (u,V) ∧ r (u,V) = r₀ (u,V) ∧ φ (u,V) = φ₀ (u,V)) →
    ∀ p ∈ S,
      0 < r p ∧ 0 < γ p ∧ 0 < partialV S r p ∧
      ((∫ w in V..p.2, (partialV S ψ (p.1,w))^2) +
        (∫ s in p.1..t, ∫ w in V..p.2, |s|⁻¹*(partialV S ψ (s,w))^2) ≤
        C*|p.1|^(2+(4*(n:ℝ)-1)/(8*(n:ℝ)^2)-2*η)) ∧
      ((∫ s in p.1..t, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
        C*|p.1|^((5*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*η)) ∧
      abs (|p.1|^A/γ p-stripInvGammaWeight Λ A t gEnd p) ≤
        C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(A+2)) ∧
      |partialV S r p-stripDvRA Λ A t gEnd rVEnd p| ≤
        C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(A+2)) := by
  intro S ψ₀ ψ γ₀ γ hSol₀ hRows hSol hPos hOut hIn p hp
  have hStrip : S = uIcc t uIn ×ˢ uIcc V 0 := by
    rw [uIcc_of_ge hu.le,uIcc_of_le hV.le]
    ext q
    simp only [S,strip2,mem_ofPred_eq,mem_prod,mem_Icc]
    tauto
  have hCompact : IsCompact S := by
    rw [hStrip,uIcc_of_ge hu.le,uIcc_of_le hV.le]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨q,hq,hMin⟩ := hCompact.exists_isMinOn ⟨p,hp⟩ hSol.2.2.2.1.continuousOn
  obtain ⟨q₀,hq₀,hMin₀⟩ := hCompact.exists_isMinOn ⟨p,hp⟩ hSol₀.2.2.2.1.continuousOn
  let R := min (r q) (r₀ q₀)
  have hR : 0 < R := lt_min (hPos q hq) (hRows q₀ hq₀).1
  have hEq := Goursat.gt17_uniqueness_doubleNull hR (hStrip ▸ hSol) (hStrip ▸ hSol₀)
    (fun z hz => (min_le_left _ _).trans (hMin (hStrip.symm ▸ hz)))
    (fun z hz => (min_le_right _ _).trans (hMin₀ (hStrip.symm ▸ hz)))
    (fun w hw => hOut w (by rwa [uIcc_of_le hV.le] at hw))
    (fun u hw => hIn u (by rwa [uIcc_of_ge hu.le] at hw))
  have fields {q : ℝ × ℝ} (hq : q ∈ S) := hEq q (hStrip ▸ hq)
  have hr : EqOn r r₀ S := fun q hq => (fields hq).2.1
  have hφ : EqOn φ φ₀ S := fun q hq => (fields hq).2.2
  have hγ : γ p = γ₀ p := by
    change Ω p/partialV S r p = Ω₀ p/partialV S r₀ p
    rw [(fields hp).1,Calc.partialV_congr hr hp]
  have hψ : EqOn ψ ψ₀ S := by
    intro q hq
    have hEdge : (q.1,V) ∈ S := ⟨hq.1,hq.2.1,le_rfl,hV.le⟩
    have hTop : (t,q.2) ∈ S := ⟨hu.le,le_rfl,hq.2.2⟩
    have hCorner : (t,V) ∈ S := ⟨hu.le,le_rfl,le_rfl,hV.le⟩
    simp only [ψ,ψ₀,stripPsi,stripPhiA,hφ hq,hφ hEdge,hφ hTop,hφ hCorner]
  have hLine w (hw : w ∈ uIcc V p.2) : (p.1,w) ∈ S := by
    rw [uIcc_of_le hp.2.2.1] at hw
    exact ⟨hp.1,hp.2.1,hw.1,hw.2.trans hp.2.2.2⟩
  have hVert :
      (∫ w in V..p.2, (partialV S ψ (p.1,w))^2) =
      ∫ w in V..p.2, (partialV S ψ₀ (p.1,w))^2 := by
    apply intervalIntegral.integral_congr
    intro w hw
    dsimp only
    rw [Calc.partialV_congr hψ (hLine w hw)]
  have hHor s (hs : s ∈ uIcc p.1 t) : uIn ≤ s ∧ s ≤ t := by
    rw [uIcc_of_le hp.2.1] at hs
    exact ⟨hp.1.trans hs.1,hs.2⟩
  have hBulk :
      (∫ s in p.1..t, ∫ w in V..p.2, |s|⁻¹*(partialV S ψ (s,w))^2) =
      ∫ s in p.1..t, ∫ w in V..p.2, |s|⁻¹*(partialV S ψ₀ (s,w))^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro w hw
    have hq : (s,w) ∈ S := ⟨(hHor s hs).1,(hHor s hs).2,(hLine w hw).2.2⟩
    dsimp only
    rw [Calc.partialV_congr hψ hq]
  have hFlux :
      (∫ s in p.1..t, |s|^(c^2)*(partialU S ψ (s,p.2))^2) =
      ∫ s in p.1..t, |s|^(c^2)*(partialU S ψ₀ (s,p.2))^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hq : (s,p.2) ∈ S := ⟨(hHor s hs).1,(hHor s hs).2,hp.2.2⟩
    dsimp only
    rw [Calc.partialU_congr hψ hq]
  rw [hr hp,hγ,Calc.partialV_congr hr hp,hVert,hBulk,hFlux]
  exact hRows p hp

end CriticalCollapse.RrChainC
