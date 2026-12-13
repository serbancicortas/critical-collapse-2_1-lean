module

public import CriticalCollapse.Proofs.BnChainB.ActualFirstStripTransition
public import CriticalCollapse.Proofs.BnChainB.RetainedFirstStripGeometry
public import CriticalCollapse.Proofs.BnChainB.RetainedChartTransport

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem NCData RrChainB RrChainC Rrx294 DoubleNull BnChainA Geom RrChainA RrChainD

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₃/P₄).
The actual corrected integral charts control both closed first-strip
sides of the retained development. The native fields are its own
pullbacks, and the transferred estimates use the original closed side
as the within-domain derivative set. -/
theorem bncdCH_on_retained_first_strip
    {n : ℕ} {Λ M : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ U > 0, ∀ {uIn V0 : ℝ}, uIn ∈ Ioo (-U) 0 → 0 < V0 →
    ∃ e > 0,
    ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    ∀ {vStar : ℝ}, vStar < 0 → ∀ {E : Set ℝ}, IsCompact E → E ⊆ Ioo 0 (min e (eps1 uIn)) →
    (∀ ε ∈ E, uEps ε < vStar) →
    let c := b0c n
    let l := fun ε => firstStripPowerV c ε (uEps ε)
    let b := fun ε => firstStripPowerV c ε (epsilonSeam c Λ ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log
      (2*partialV (b0D uIn) (fun p => r (toUV n p)) (uEps ε,outgoingPowerInverse (firstStripIndex c ε) V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε => renormalizedV (H ε) (b ε)
    let χ := bnc01CommonCoordinate n vStar ∘ b0Vchart n
    ∃ B > uIn, B < 0 ∧ ∃ C > 0,
    ∀ ε ∈ E, ∀ a b' : ℝ,
      (a = uIn ∧ b' = uEps ε) ∨ (a = uEps ε ∧ b' = epsilonSeam c Λ ε) →
      let J := Icc (χ a) (χ b')
      let S := Icc (F ε (firstStripPowerV c ε a)) (F ε (firstStripPowerV c ε b'))
      let x := F ε ∘ ((fun v : ℝ => -(-v)^(1-(cEps c ε)^2)) ∘ invFunOn χ (Icc uIn B))
      let xi := (χ ∘ outgoingPowerInverse (firstStripIndex c ε)) ∘
        invFunOn (F ε) (Icc (firstStripPowerV c ε a) (firstStripPowerV c ε b'))
      let Q := (fun p : ℝ × ℝ => (p.1,χ p.2)) ''
        (firstStrip c Λ uIn ε ∩ {p : ℝ × ℝ | p.2 ∈ Icc a b'})
      ∀ cut ≥ (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn (uEps ε) (bnc01CommonCoordinate n vStar cut)) Ω r φ →
      let D := paperChartDomain univ S xi Q
      let Ωw := paperChartLapse S xi Ω
      let rw := paperChartField xi r
      let φw := paperChartField xi φ
      let ellw := fun p => Real.log (Ωw p)
      let ell := fun p => Real.log (Ω p)
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] rw) p| + |((partialV D)^[j] φw) p| +
        |((partialV D)^[j] ellw) p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] rw) p| +
        |partialU D ((partialV D)^[j] φw) p| +
        |partialU D ((partialV D)^[j] ellw) p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ Q,
        |((partialV Q)^[j] r) p| + |((partialV Q)^[j] φ) p| +
        |((partialV Q)^[j] ell) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ Q,
        |partialU Q ((partialV Q)^[j] r) p| +
        |partialU Q ((partialV Q)^[j] φ) p| +
        |partialU Q ((partialV Q)^[j] ell) p| ≤ C := by
  obtain ⟨UT,hUT,hTransition⟩ := bncdCH_actual_first_strip_transition hn hΛ
  obtain ⟨UG,hUG,hGeom⟩ := bncdCH_retained_first_strip_geometry hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min UT (min UG (min US (1/2)))
  refine ⟨U,lt_min hUT (lt_min hUG (lt_min hUS (by norm_num))),?_⟩
  intro uIn V0 hu hV0
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have huS : |uIn| ≤ US := huAbs.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₁ : -1 < uIn := by
    have hh := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [abs_of_neg hu.2] at hh
    linarith only [hh]
  obtain ⟨eG,heG,hSides⟩ := hGeom uIn huG
  let e := min eS eG
  refine ⟨e,lt_min heS heG,?_⟩
  intro Ωb rb φb hBG vStar hStar E hE hRange hεStar c l b Hhat H F χ
  have hCap (ε : ℝ) (he : ε ∈ E) : ε < eps1 uIn :=
    (hRange he).2.trans_le (min_le_right _ _)
  have hCutS (ε : ℝ) (he : ε ∈ E) : ε ≤ eS :=
    (hRange he).2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRange16 : E ⊆ Ioc (0 : ℝ) (1/16) := fun ε he => ⟨(hRange he).1,(hCutS ε he).trans heS16⟩
  obtain ⟨B,hB,hB0,K,hK,_,_,hCharts⟩ :=
    hTransition hu.2 (huAbs.trans (min_le_left _ _)) hV0 Ωb rb φb hBG hStar hE hRange16 hCap
  obtain ⟨C,hC,hTransfer⟩ := bncdCH_on_retained_piece K M hK hM
  refine ⟨B,hB,hB0,C,hC,?_⟩
  intro ε he a b' hSide J S x xi Q cut hCut Ω r φ hSol D Ωw rw φw ellw ell hPure hMixed
  let t := uEps ε
  let s := epsilonSeam c Λ ε
  have ht : uIn < t := ((bn01_between_iff hu.2 hu₁ (hRange he).1).2 (hCap ε he)).1
  obtain ⟨hts,hsb,hb0,_,_⟩ := hSeam uIn hu.2 huS ε (hRange he).1 (hCutS ε he) ht
  have hs := hsb.trans hb0
  have ht0 := hts.trans hs
  have hab : a < b' := by
    rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ht
    · exact hts
  obtain ⟨hMap,hChart,hJets,hLow,_,_⟩ := hCharts ε he a b' hab hSide
  have hGeoRange : ε ∈ Ioo 0 (min eG (eps1 uIn)) :=
    ⟨(hRange he).1,(hRange he).2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  obtain ⟨hSubL,hUDL,hClL,hSubR,hUDR,hClR⟩ :=
    hSides ε hGeoRange vStar ⟨hεStar ε he,hStar⟩ cut hCut
  let P := kM uIn t (bnc01CommonCoordinate n vStar cut)
  let S₁ := firstStrip c Λ uIn ε
  let g := fun p : ℝ × ℝ => (p.1,χ p.2)
  have hn₁ : 1 ≤ n := by omega
  have hχu : χ uIn = uIn := bnc01_common_centre hn₁ hStar (ht.le.trans (hεStar ε he).le)
  have hχM : StrictMonoOn χ (Iio (0 : ℝ)) := by
    intro y hy z hz hyz
    exact (bnc01_common_smooth hn₁ hStar).2.1 ((b0Vchart_lt_iff hn₁ hy hz).2 hyz)
  have hlower (p : ℝ × ℝ) (hp : p ∈ S₁) : uIn ≤ p.2 := by
    have hMem : g p ∈ P := by
      rcases le_total p.2 t with h | h
      · exact hSubL (mem_image_of_mem _ ⟨hp,h⟩)
      · exact hSubR (mem_image_of_mem _ ⟨hp,h⟩)
    have hh : uIn ≤ χ p.2 := hMem.1.trans hMem.2.2.1
    exact (hχM.le_iff_le hu.2 (hp.2.trans_lt hs)).mp (hχu.symm ▸ hh)
  have hQBox : Q ⊆ (univ : Set ℝ) ×ˢ J := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,(hMap p.2 hp.2).1⟩
  have hQ : Q ⊆ P ∧ UniqueDiffOn ℝ Q ∧ Q ⊆ closure (interior Q) := by
    rcases hSide with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hEq : Q = g '' (S₁ ∩ {p : ℝ × ℝ | p.2 ≤ t}) := by
        apply congrArg (fun A : Set (ℝ × ℝ) => g '' A)
        ext p
        change (p ∈ S₁ ∧ p.2 ∈ Icc a b') ↔ p ∈ S₁ ∧ p.2 ≤ t
        rw [ha,hb]
        exact ⟨fun hp => ⟨hp.1,hp.2.2⟩,fun hp => ⟨hp.1,hlower p hp.1,hp.2⟩⟩
      rw [hEq]
      exact ⟨hSubL,hUDL,hClL⟩
    · have hEq : Q = g '' (S₁ ∩ {p : ℝ × ℝ | t ≤ p.2}) := by
        apply congrArg (fun A : Set (ℝ × ℝ) => g '' A)
        ext p
        change (p ∈ S₁ ∧ p.2 ∈ Icc a b') ↔ p ∈ S₁ ∧ t ≤ p.2
        rw [ha,hb]
        exact ⟨fun hp => ⟨hp.1,hp.2.1⟩,fun hp => ⟨hp.1,hp.2,hp.1.2⟩⟩
      rw [hEq]
      exact ⟨hSubR,hUDR,hClR⟩
  exact hTransfer Λ univ J S x xi Q P Ω r φ ordConnected_univ nontrivial_univ
    hChart hQBox hQ.1 hQ.2.1 hQ.2.2 hSol hLow (fun j hj hj4 => (hJets j hj hj4).1) hPure hMixed

end CriticalCollapse.BnChainB
