module

public import CriticalCollapse.Proofs.BnChainA.ExteriorRegionalOverlap
public import CriticalCollapse.Proofs.BnChainA.ContinuationPositive
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191 Gcc258 BnChainB DoubleNull

/-- BNASM-B2. From an attained incoming
corner, a closed native rectangle with the same characteristic traces
supplies a finite lapse bound up to its far edge on the same maximal
development. GT-CONT-M then attains that edge. This applies to the
closed second strip and to the full exterior rectangle. -/
theorem bnasmB2_advance_from_native_reference {Λ uIn a X η lo hi : ℝ}
    (hΛ : Λ < 0) {A : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hdata : MixedData 3 Λ uIn a X η A XL Ωd rd φd)
    (hcone : ∀ t ∈ Icc a X, 0 < derivWithin (fun s => (XL s).1) (Icc a X) t)
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A
      (fun p => Real.exp (mixedDatum a A XL p).2.1)
      (fun p => (mixedDatum a A XL p).1) (fun p => (mixedDatum a A XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    {χ χi : ℝ → ℝ} (hwidth : lo < hi)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo hi) (Icc (χ lo) (χ hi)))
    (hseam : a < χ lo) (htop : χ hi ≤ X)
    (hstart : (uIn,χ lo) ∈ d.domain)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (kR uIn a lo hi) Ω r φ)
    (hpos : ∀ q ∈ kR uIn a lo hi, 0 < r q)
    (htrace : ∀ q ∈ dataR uIn a lo hi, (q.1,χ q.2) ∈ d.domain →
      Ω q = paperChartLapse (Icc lo hi) χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q) :
    kM uIn a (χ hi) ⊆ d.domain := by
  let J := Icc lo hi
  let Q := kR uIn a lo hi
  let K := kM uIn a (χ hi)
  let Klo := kM uIn a (χ lo)
  have hlo : lo ∈ J := ⟨le_rfl,hwidth.le⟩
  have hInto : K ⊆ kM uIn a X := fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans htop⟩
  have hPast : IsBPast (kM uIn a X) K := ⟨hInto,
    fun _ hp _ hq hb => ⟨hq.1,hq.2.1,hq.2.2.1,hb.2.trans hp.2.2.2⟩⟩
  have hLocover : Klo ⊆ d.domain := by
    intro p hp
    have hK : p ∈ kM uIn a X :=
      ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (d.sub hstart).2.2.2⟩
    exact d.past.2 (uIn,χ lo) hstart p hK ⟨hp.1,hp.2.2.2⟩
  obtain ⟨L,hL⟩ := (isCompact_kM uIn a (χ lo)).bddAbove_image
    (d.solution.2.2.1.continuousOn.mono hLocover)
  have hDer : ContinuousOn (derivWithin χ J) J :=
    (hχ.contDiffOn.derivWithin hχ.uniqueDiffOn (m := 0) (by norm_num)).continuousOn
  obtain ⟨v,hv,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨lo,hlo⟩ hDer
  let j := derivWithin χ J v
  have hj : 0 < j := hχ.derivWithin_pos (by norm_num) hv
  obtain ⟨M,hM⟩ := (show IsCompact Q from isCompact_Icc.prod isCompact_Icc).bddAbove_image
    hsol.2.2.1.continuousOn
  have hOverlap := bnasmB2_native_exterior_overlap d hχ hseam hsol hpos htrace
  have hLapse : ∀ p ∈ d.domain ∩ K, d.lapse p ≤ max L (M/j) := by
    intro p hp
    by_cases hpLo : p.2 ≤ χ lo
    · exact (hL ⟨p,⟨hp.2.1,hp.2.2.1,hp.2.2.2.1,hpLo⟩,rfl⟩).trans
        (le_max_left _ _)
    · have hpHi : p.2 ∈ Icc (χ lo) (χ hi) := ⟨le_of_not_ge hpLo,hp.2.2.2.2⟩
      have hV := hχ.mapsTo_inv hpHi
      have hEq := hχ.rightInvOn hpHi
      have hQ : (p.1,χi p.2) ∈ Q := ⟨⟨hp.2.1,hp.2.2.1⟩,hV⟩
      have hReached : (p.1,χ (χi p.2)) ∈ d.domain := by rw [hEq]; exact hp.1
      have hΩ := (hOverlap _ hQ hReached).1
      change Ω (p.1,χi p.2) = d.lapse (p.1,χ (χi p.2))*derivWithin χ J (χi p.2) at hΩ
      rw [hEq] at hΩ
      have hBound := hM ⟨(p.1,χi p.2),hQ,rfl⟩
      rw [hΩ] at hBound
      apply le_trans _ (le_max_right L (M/j))
      exact (le_div_iff₀ hj).2
        ((mul_le_mul_of_nonneg_left (hMin hV) (d.solution.2.2.2.2.2.1 p hp.1).le).trans hBound)
  obtain ⟨c₀,hc₀,hRadius⟩ := bndO1_radius_bounds_from_data hΛ hdata hcone d
  obtain ⟨_,_,_,hCont⟩ := Rm267.gtContM hΛ hdata d hmax
  exact hCont K c₀ (max L (M/j)) (isCompact_kM uIn a (χ hi)) hPast hc₀
    (fun p hp => ⟨(hRadius p hp.1.1).2,hLapse p hp.1⟩)

end CriticalCollapse.BnChainA
