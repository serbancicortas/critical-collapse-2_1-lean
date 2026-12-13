module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.RadiusThird
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.SourceC0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.LapseContract
public import CriticalCollapse.Proofs.RiiOwnerC.Closure4.PointwiseFromLapse
public import CriticalCollapse.Proofs.RiiOwnerC.RegularityNodes
public import CriticalCollapse.Proofs.RiiOwnerC.Closure4.ClosedJetTransfer

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure4
open Set Filter Topology

section LapseInput
variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)

include hn hΛ hA

/-- Graph node P:main-proposition-region-ii#extension-to-C0-minus (L.1821):
all quantitative pointwise rows, actual chart identification and a closed
C3/C4/C3 solution, with the entire third-lapse cancellation
predecessor instantiated internally. Every other supplier is instantiated internally on the same
source fields. Constants precede both signs, the initial time and fields. -/
theorem extensionToC0Minus_of_lapseCancellation :
      ∃ UE > 0, ∃ CE > 0, ∀ c : ℝ,
        c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-UE) 0,
        ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ →
        HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      ∃ Ω2V rV φV : ℝ × ℝ → ℝ,
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let N : ℝ := n
      let α := alphaC c
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      IsDoubleNullSolution 3 Λ P Ω2V rV φV ∧
      (∀ p ∈ regionII c Λ uIn,
        rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω p) ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        CE⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ CE * |p.1| ∧
        CE⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ CE * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        CE⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ CE * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        CE⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ CE * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ CE * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ CE * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          CE * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ CE * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CE * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ CE * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          CE * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ CE * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ CE * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) := by
  obtain ⟨UP,hUP,C,hC,HP⟩ := pointwiseII_of_lapseCancellation n hn Λ hΛ A hA
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := Closure3.sourceC0Contracts n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Closure3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := (Closure3.lapseCancellation_contract n hn Λ hΛ A hA)
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UP,U0,U3,Ug,UL] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve
  let P := regionIIV n c Λ uIn
  let S := P ∪ coneC0Minus uIn
  let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
  let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
  let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have H0S := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have H3S := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have HgS := Hg c hc uIn hug Ω r φ hSol hData
  have HLS := HL c hc uIn huL Ω r φ hSol hData hCurve
  have HPS := HP c hc uIn huP Ω r φ hSol hData hCurve
  obtain ⟨OE,RE,ΦE,eO,eR,eΦ,hE⟩ := RiiOwnerC.extensionToC0Minus_of_sourceTopNodes
    n hn Λ C0 C3 CL hΛ c hc uIn O R Φ HgS.1 HgS.2 H0S.1
    ⟨hC3,by
      simpa only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] using H3S⟩ ⟨hCL,HLS⟩
  have hP : UniqueDiffOn ℝ P := (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hPS : P ⊆ S := subset_union_left
  have hPDV : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,Or.inr hq,rfl⟩
  have hRP : ContDiffOn ℝ 4 R P := (HgS.2.2.1.mono hPDV).of_le (by simp)
  have hΦP : ContDiffOn ℝ 3 Φ P := (HgS.2.2.2.mono hPDV).of_le (by simp)
  have hOP : ContDiffOn ℝ 3 O P := (HgS.2.1.mono hPDV).of_le (by simp)
  have hlP : ContDiffOn ℝ 3 (fun p => Real.log (O p)) P :=
    hOP.log (fun p hp => (HgS.1.2.2.2.2.2.1 p (hPDV hp)).ne')
  have hlE : ContDiffOn ℝ 3 (fun p => Real.log (OE p)) S :=
    hE.2.2.1.log (fun p hp => (hE.2.2.2.2.2.1 p hp).ne')
  have el : EqOn (fun p => Real.log (OE p)) (fun p => Real.log (O p)) P :=
    fun p hp => congrArg Real.log (eO hp)
  obtain ⟨_,erV,erUU,_,erVV,erUUV,erUVV,erVVV⟩ :=
    closedJetTransfer_three hP hE.2.1 hPS (hE.2.2.2.1.of_le (by norm_num))
      (hRP.of_le (by norm_num)) eR
  obtain ⟨epU,epV,_,epUV,epVV,_,epUVV,epVVV⟩ :=
    closedJetTransfer_three hP hE.2.1 hPS hE.2.2.2.2.1 hΦP eΦ
  obtain ⟨elU,elV,_,elUV,elVV,_,_,elVVV⟩ :=
    closedJetTransfer_three hP hE.2.1 hPS hlE hlP el
  have erVVVV := closedJetTransfer_four hP hE.2.1 hPS hE.2.2.2.1 hRP eR
  refine ⟨OE,RE,ΦE,hE,?_,?_⟩
  · intro p hp
    have hpV : (p.1,coordV n p.2) ∈ P := ⟨p,hp,rfl⟩
    have he : Eiib299.chartW n (p.1,coordV n p.2) = p := by
      simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hp.2.2.2.le]
    refine ⟨?_,?_,?_⟩
    · exact (eR hpV).trans (congrArg r he)
    · exact (eΦ hpV).trans (congrArg φ he)
    · rw [eO hpV]
      dsimp only [O]
      rw [he]
  · intro p hp
    have hpC : (uCurve c Λ (-|p.2|^(2*n)),p.2) ∈ P := by
      have HH := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
      exact HH.2 _ ⟨HH.1,le_rfl⟩
    dsimp only
    rw [eR hp,eO hp,erV hp,epU hp,epV hp,epUV hp,elU hp,elV hp,elV hpC,
      erVV hp,erUU hp,epVV hp,epUVV hp,elUV hp,elVV hp,erUUV hp,erUVV hp,
      erVVV hp,epVVV hp,elVVV hp,erVVVV hp]
    exact HPS p hp

end LapseInput
end CriticalCollapse.RiiOwnerC.Closure4
