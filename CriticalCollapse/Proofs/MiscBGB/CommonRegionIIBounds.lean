module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.ActualBackgroundBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Gt36

/-- IIF-BG actual common-chart Region II bounds (II-F-CLOSE section
2.1 S1-S6): every source row transfers to the full glued-domain fields,
with source restrictions and boundary derivatives proved internally.
The same coefficient and cone cutoff precede all points. -/
theorem bgCommon_regionII_firstStripBounds {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let phi := bgCommonScalar hn hΛ uIn
      let g := bondiGamma D O r
      ∀ p ∈ B0.toUV n '' B0.regionII n Λ uIn,
        |p.1|/3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
        O p = g p * partialV D r p ∧ O p ≤ C * |p.1|^(b0c n^2) ∧
        partialV D r p ≤ C * (|p.1|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        g p ≤ C * |p.1|^(b0c n^2)/
          (|p.1|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        |partialU D phi p| ≤ C * |p.1|^(-1:ℝ) ∧
        |partialV D phi p| ≤ C *
          (|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(b0c n^2+1)) := by
  obtain ⟨U,hU,hU1,hUS,C,hC,H⟩ := bgSource_regionII_firstStripBounds hn hΛ
  refine ⟨U,hU,hU1,hUS,C,hC,?_⟩
  intro uIn huIn D O r phi g p hp
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1,hUS],huIn.2⟩
  have hv := bgCommon_regionII_eq hn hΛ uIn huS
  have hd := bgCommon_regionII_partials hn hΛ uIn huS p hp
  have hg : g p = bondiGamma (B0.toUV n '' B0.regionII n Λ uIn)
      (bgSourceOutgoingLapse hn hΛ uIn) (bgSourceOutgoingRadius hn hΛ uIn) p := by
    change O p / partialV D r p = _
    dsimp only [O,D,r]
    rw [hv.1 hp,hd.2.1]
    rfl
  have hb := H uIn huIn p hp
  simpa only [D,O,r,phi,hv.1 hp,hv.2.1 hp,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hg] using hb

end CriticalCollapse.MiscBGB
