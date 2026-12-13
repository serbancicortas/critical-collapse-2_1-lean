module

public import CriticalCollapse.Proofs.Boot271.Mixed
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Geom LocRi191 Gcc258 NCData Elem

/-- RR-64-B1, GT-CONT §2.9. The landed mixed continuation theorem
takes the first-strip bounds from compact backward pasts to the whole
closed strip. The only initial sublevel values needed are on the actual
matching curve. The local quantitative hypotheses are kept explicit
in this continuation step. -/
theorem firstStrip_mixedSweep_of_localBounds {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (c eps : ℝ), 0 < eps → 3/4 ≤ (cEps c eps)^2 →
      ∀ uIn ∈ Ico (-U) 0, ∀ X η : ℝ,
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let RI := regionIEps uIn t c Λ eps
      let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCap}
      let P := kM uIn t vCap
      uIn < t → vCap ≤ X →
      ∀ (a₀ : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ω r φ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a₀ XL Ω r φ →
      ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
        (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
      IsMaximalBackwardDevelopment d → RI ⊆ d.domain →
      ∀ (q : Fin 4 → (ℝ × ℝ) → ℝ) (M₀ H : ℝ), 0 ≤ H →
      (∀ i, ContinuousOn (q i) (d.domain ∩ S)) →
      (∀ p ∈ RI, (p.2-p.1)/4 ≤ d.radius p ∧ d.lapse p ≤ M₀) →
      (∀ i, ∀ p ∈ curveEps uIn t c Λ eps, q i p ≤ 1) →
      (∀ G, IsCompact G → IsBPast (kM uIn t X) G →
        RI ⊆ G → G ⊆ d.domain ∩ P →
        (∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1) →
        (∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1/2) ∧
        (∀ p ∈ G ∩ S, |p.1|/4 ≤ d.radius p ∧
          d.lapse p ≤ H*|p.1|^((cEps c eps)^2)*|p.2|^(-(cEps c eps)^2))) →
      P ⊆ d.domain ∧ (∀ i, ∀ p ∈ S, q i p ≤ 1/2) ∧
      ContDiffOn ℝ 3 d.lapse P ∧ ContDiffOn ℝ 4 d.radius P ∧
      ContDiffOn ℝ 3 d.scalar P := by
  obtain ⟨UC,hUC,HC⟩ := firstStrip_compactPastCover hΛ
  obtain ⟨UB,hUB,HB⟩ := firstStrip_continuationBoundary hΛ
  refine ⟨min UC UB,lt_min hUC hUB,?_⟩
  intro c eps he ha uIn hu X η t vCap RI S P hIn hCap a₀ XL Ω r φ hMix d hMax hRI
    q M₀ H hH hCont hKnown hInitial hLocal
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  obtain ⟨hUnion,hCurve,hRIc,hPc,hRIpast,hPpast⟩ := HC c eps he ha uIn huC X hCap
  change RI ∪ S = P at hUnion
  obtain ⟨hClosure,hAbove⟩ := HB c eps he ha uIn huB hIn
  have hcl : closure (P \ RI) = S := hUnion ▸ hClosure
  have hRIP : RI ⊆ P := hUnion ▸ subset_union_left
  have hpC : IsCompact P := hUnion ▸ hPc
  have hpPast : IsBPast (kM uIn t X) P := hUnion ▸ hPpast
  let M₁ := H*|uIn|^((cEps c eps)^2)*|vCap|^(-(cEps c eps)^2)
  have hbs1 : ∀ i, ∀ p ∈ d.domain ∩ S, tauM p = 0 ∨ p ∈ RI → q i p ≤ 1 := by
    intro i p hp hZero
    have hStrict := hAbove p hp.2
    have hNot : tauM p ≠ 0 := by
      change p.2-p.1 ≠ 0
      exact (sub_pos.mpr hStrict).ne'
    have hC : p ∈ curveEps uIn t c Λ eps := hCurve ▸ ⟨hZero.resolve_left hNot,hp.2⟩
    exact hInitial i p hC
  have hbs2 (G) (hGc : IsCompact G) (hGp : IsBPast (kM uIn t X) G)
      (hRIG : RI ⊆ G) (hGD : G ⊆ d.domain ∩ P)
      (hWeak : ∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1) :
      ∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1/2 := (hLocal G hGc hGp hRIG hGD hWeak).1
  have hbs3 (G) (hGc : IsCompact G) (hGp : IsBPast (kM uIn t X) G)
      (hRIG : RI ⊆ G) (hGD : G ⊆ d.domain ∩ P)
      (hWeak : ∀ i, ∀ p ∈ G ∩ S, q i p ≤ 1) :
      ∀ p ∈ G ∩ S, (1/4)*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M₁ := by
    have hc := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
    have hh := firstStrip_mixedContinuationMajorants hΛ he hc hH
      (T := G ∩ S) (Ω := d.lapse) (r := d.radius) inter_subset_right
      (hLocal G hGc hGp hRIG hGD hWeak).2
    intro p hp
    exact ⟨by linarith only [(hh p hp).1],(hh p hp).2⟩
  have Hs := Boot271.gtContBoot_typeM (P₀ := RI) (P := P) (c₀ := 1/4) (c₁ := 1/4)
    (M₀ := M₀) (M₁ := M₁) hΛ hMix d hMax (by norm_num) (by norm_num)
    hRIc hRIpast hpC hpPast hRIP hRI q
    (by simpa only [hcl] using hCont)
    (by intro p hp; exact ⟨by linarith only [(hKnown p hp).1],(hKnown p hp).2⟩)
    (by simpa only [hcl] using hbs1)
    (by simpa only [hcl] using hbs2)
    (by simpa only [hcl] using hbs3)
  exact ⟨Hs.1,by simpa only [hcl] using Hs.2,
    d.solution.2.2.1.mono Hs.1,d.solution.2.2.2.1.mono Hs.1,
    d.solution.2.2.2.2.1.mono Hs.1⟩

end CriticalCollapse.EpsChainB
