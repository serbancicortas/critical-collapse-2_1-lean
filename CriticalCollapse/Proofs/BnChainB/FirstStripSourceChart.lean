module

public import CriticalCollapse.Proofs.BnChainB.FirstStripSourceJets
public import CriticalCollapse.Proofs.BnChainB.FirstStripPowerJets
public import CriticalCollapse.Proofs.BnChainB.FirstStripChartBounds

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function Elem RrChainB RrChainC DoubleNull

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5).
The first-strip chart uses the actual inverse power and logarithm of the
background slope, with the constant extension on the early side. On
both closed sides it and its inverse have uniform jets through order
four, and the log Jacobian has uniform jets through order three. -/
theorem bncdCH_first_strip_source_chart
    {D S : Set (ℝ × ℝ)} {E M T : Set ℝ} {r : ℝ × ℝ → ℝ}
    {c : ℝ} {a l b vEnd : ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : IsCompact S) (hSub : S ⊆ D)
    (hr : ContDiffOn ℝ 4 r D) (hPos : ∀ p ∈ D, 0 < partialV D r p)
    (hE : E ⊆ Ioc (0:ℝ) 1)
    (hM : IsCompact M) (hT : IsCompact T) (hNeg : T ⊆ Iio (0:ℝ))
    (hm : ∀ ε ∈ E, firstStripIndex c ε ∈ M ∧ 0 < firstStripIndex c ε)
    (hwidth : ∀ ε ∈ E, a ε < l ε ∧ l ε < b ε ∧ uEps ε < vEnd ε)
    (hTstrip : ∀ ε ∈ E, Icc (l ε) (b ε) ⊆ T)
    (hTrace : ∀ ε ∈ E, ∀ v ∈ Icc (uEps ε) (vEnd ε), (uEps ε,v) ∈ S)
    (hEnds : ∀ ε ∈ E,
      let m := firstStripIndex c ε
      vEnd ε < 0 ∧ l ε = -|uEps ε|^(1/(2*m)) ∧ b ε = -|vEnd ε|^(1/(2*m))) :
    let x := fun ε => outgoingPowerInverse (firstStripIndex c ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log (2*partialV D r (uEps ε,x ε V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε V => b ε + ∫ t in b ε..V, Real.exp (H ε t)
    ∃ B > 0, ∃ K ≥ 1, ∀ ε ∈ E, ∀ L U : ℝ,
      (L = a ε ∧ U = l ε) ∨ (L = l ε ∧ U = b ε) →
      let I := Icc L U
      let J := Icc (F ε L) (F ε U)
      let G := invFunOn (F ε) I
      IsIncrDiffeoOn 4 (F ε) G I J ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ V ∈ I, |iteratedDerivWithin j (F ε) I V| ≤ K) ∧
        (∀ W ∈ J, |iteratedDerivWithin j G J W| ≤ K)) ∧
      (∀ V ∈ I, K⁻¹ ≤ derivWithin (F ε) I V) ∧
      (∀ W ∈ J, K⁻¹ ≤ derivWithin G J W) ∧
      ContDiffOn ℝ 3 (fun V => Real.log (derivWithin (F ε) I V)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ V ∈ I,
        |iteratedDerivWithin j (fun V' => Real.log (derivWithin (F ε) I V')) I V| ≤ B) := by
  intro x Hhat H F
  obtain ⟨Kx,hKx,power⟩ := bncdCH_first_strip_power_jets hM hT hNeg
  have hPower ε (hε : ε ∈ E) :=
    power (firstStripIndex c ε) (hm ε hε).1 (l ε) (b ε) (hwidth ε hε).2.1 (hTstrip ε hε)
  have hMap ε (hε : ε ∈ E) :
      MapsTo (x ε) (Icc (l ε) (b ε)) (Icc (uEps ε) (vEnd ε)) := by
    have hEnds' := hEnds ε hε
    have hl : x ε (l ε) = uEps ε := by
      rw [hEnds'.2.1]
      exact rrF1ChDef_powerInverse_left (hm ε hε).2 (uEps_neg (hE hε).1)
    have hb : x ε (b ε) = vEnd ε := by
      rw [hEnds'.2.2]
      exact rrF1ChDef_powerInverse_left (hm ε hε).2 hEnds'.1
    have hMono := (rrF1ChDef_powerInverseGeometry (hm ε hε).2).2.monotoneOn
    have hNegAt : Icc (l ε) (b ε) ⊆ Iio (0:ℝ) := (hTstrip ε hε).trans hNeg
    have hwidth' := (hwidth ε hε).2.1.le
    intro V hV
    exact ⟨hl ▸ hMono (hNegAt ⟨le_rfl,hwidth'⟩) (hNegAt hV) hV.1,
      hb ▸ hMono (hNegAt hV) (hNegAt ⟨hwidth',le_rfl⟩) hV.2⟩
  obtain ⟨B,hB,logJets⟩ := bncdCH_first_strip_source_log_jets (x := x)
    hKx hD hS hSub hr hPos (fun _ hε => ⟨(hE hε).1.le,(hE hε).2⟩) (fun ε hε => (hwidth ε hε).2) hTrace
    (fun ε hε => (hPower ε hε).1) hMap
    (fun ε hε j _ hj V hV => (hPower ε hε).2 j hj V hV)
  obtain ⟨K,hK,chart⟩ := bncdCH_first_strip_integral_sides B hB.le
  refine ⟨B,hB,K,hK,?_⟩
  intro ε hε L U hSide
  have hAB := (hwidth ε hε).1
  have hBC := (hwidth ε hε).2.1
  have hLeft : EqOn (H ε) (fun _ => Hhat ε (l ε)) (Icc (a ε) (l ε)) := by
    intro V hV
    simp [H,not_lt.mpr hV.2]
  have hRight : EqOn (H ε) (Hhat ε) (Icc (l ε) (b ε)) := by
    intro V hV
    rcases hV.1.eq_or_lt with he | he
    · subst V
      simp [H]
    · simp [H,he]
  have hCLeft : ContDiffOn ℝ 3 (H ε) (Icc (a ε) (l ε)) :=
    contDiffOn_const.congr hLeft
  have hCRight : ContDiffOn ℝ 3 (H ε) (Icc (l ε) (b ε)) :=
    (logJets ε hε).1.congr hRight
  have hCont : ContinuousOn (H ε) (Icc (a ε) (b ε)) := by
    rw [← Icc_union_Icc_eq_Icc hAB.le hBC.le]
    exact hCLeft.continuousOn.union_of_isClosed hCRight.continuousOn isClosed_Icc isClosed_Icc
  apply chart (a ε) (l ε) (b ε) hAB hBC (H ε) hCont ?_ L U hSide
  intro L' U' hSide'
  rcases hSide' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨hCLeft,?_⟩
    intro j hj V hV
    rw [iteratedDerivWithin_congr hLeft hV]
    cases j with
    | zero =>
      simpa only [iteratedDerivWithin_zero] using (logJets ε hε).2 0 (by omega) (l ε) ⟨le_rfl,hBC.le⟩
    | succ j =>
      simp [iteratedDerivWithin_const, hB.le]
  · exact ⟨hCRight,fun j hj V hV => by
      rw [iteratedDerivWithin_congr hRight hV]
      exact (logJets ε hε).2 j hj V hV⟩

end CriticalCollapse.BnChainB
