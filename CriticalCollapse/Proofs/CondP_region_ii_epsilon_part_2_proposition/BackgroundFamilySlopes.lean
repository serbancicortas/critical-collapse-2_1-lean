module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackgroundEndpoint
public import CriticalCollapse.Proofs.Prio14.StandingBackgroundStrip
import CriticalCollapse.Proofs.CovRootA.Chart
import CriticalCollapse.Proofs.XiOde.ApproxXiOde

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Rrx294

private theorem sourceNegative_uniqueDiffOn (n : ℕ) (hn : 4 ≤ n) (a : ℝ) :
    UniqueDiffOn ℝ (b0P n a 0) := by
  intro p hp
  let b := p.1 / 2
  have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
  have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
  have hwidth : ∀ t ∈ Icc a b, b0VGamma n t < (0 : ℝ) :=
    fun t ht => b0Vchart_neg (n := n) (ht.2.trans_lt hb)
  have hder : ∀ t ∈ Icc a b,
      HasDerivWithinAt (b0VGamma n) (deriv (b0VGamma n) t) (Icc a b) t :=
    fun t ht => (CovRootA.centreChartJacobian hn (ht.2.trans_lt hb)).2.1.hasDerivWithinAt
  have hstrip := XiOde.uniqueDiffOn_curvedStrip (hp.1.trans_lt hpb) hwidth hder
  have hpstrip : p ∈ XiOde.curvedStrip a b 0 (b0VGamma n) :=
    ⟨⟨hp.1, hpb.le⟩, hp.2.2⟩
  exact (hstrip p hpstrip).mono fun q hq => ⟨hq.1.1, hq.1.2.trans_lt hb, hq.2⟩

/-- All eight background slopes on the full-cone domain of the corrected
freeze, at every point of its closed comparison strip. -/
theorem regionIIEpsilonPart2_fullBackgroundFamilySlopes {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ω r φ,
      let D := b0P n uIn V0
      let X := b0D uIn
      IsDoubleNullSolution 2 Λ X (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      HasCenterData X (phiCenterLog c) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      IsDoubleNullSolution 3 Λ D Ω r φ → (∀ p ∈ D, 0 < partialV D r p) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
      let S := strip2 uIn (uEps ε) (coordV n (epsilonSeam c Λ ε))
      ∀ p ∈ S, (∀ q : BdFam.KFamily,
        |partialV D (q.value D Ω r φ) p| ≤ C*|p.1|^(-12:ℝ) ∧
        |partialV D (q.value D Ω r φ) p| ≤ C*|p.1|^(-20:ℝ)) ∧
        |partialV D (BdFam.KFamily.radialNull.value D Ω r φ) p| ≤ C*|p.1|^(-8:ℝ) := by
  intro c
  obtain ⟨U,hU,_,C,hC,standing⟩ := Prio14.s2_background_slopes_on_standing_strip hn hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn hu V0 hV Ω r φ D X h2 hCen hSol hPos ε he he16 S p hp
  let P := b0P n uIn 0
  have hSub : P ⊆ D := fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hV.le⟩
  have hDiff := sourceNegative_uniqueDiffOn n hn uIn
  have hSp := Model2.isDoubleNullSolution_mono hSol hSub hDiff
  have hChart (z : ℝ × ℝ) (hz : z ∈ X) :
      Ω (toUV n z) = (2*(n:ℝ)*|b0Vchart n z.2|^(2*(n:ℝ)-1))*paperLapse n Ω z ∧
      r (toUV n z) = (r ∘ toUV n) z ∧ φ (toUV n z) = (φ ∘ toUV n) z := by
    have hJ : 0 < 2*(n:ℝ)*|b0Vchart n z.2|^(2*(n:ℝ)-1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hz.2.2).ne) _)
    exact ⟨(mul_div_cancel₀ _ hJ.ne').symm,rfl,rfl⟩
  have H := standing uIn hu h2 hCen hSp hChart ε he he16
  have hpP : p ∈ P := H.1 hp
  have hRp z (hz : z ∈ P) : partialV P r z ≠ 0 := by
    rw [Model2.partialV_subset hSub hDiff hz (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSub hz))]
    exact (hPos z (hSub hz)).ne'
  have hRestrict := (Prio14.s2_bondiFamilies_restrict hSol hSub hDiff hRp).2
  have move (q : MiscBGB.KFamily) := (hRestrict q).2 hpP
  have rows (q : MiscBGB.KFamily) := (H.2 p hp).1 q
  have row (q : MiscBGB.KFamily) :
      |partialV D (q.value D Ω r φ) p| ≤ C*|p.1|^(-12:ℝ) ∧
      |partialV D (q.value D Ω r φ) p| ≤ C*|p.1|^(-20:ℝ) := by
    rw [← move q]
    exact ⟨(rows q).1,(rows q).2.1⟩
  constructor
  · intro q
    cases q with
    | gamma i => exact row (.gamma i)
    | gammabar i => exact row (.gammabar i)
    | scalar i => exact row (.scalar i)
    | radialNull => exact row .radialNull
  · change |partialV D (MiscBGB.KFamily.radialNull.value D Ω r φ) p| ≤ _
    rw [← move .radialNull]
    exact (H.2 p hp).2

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_fullBackgroundFamilySlopes
