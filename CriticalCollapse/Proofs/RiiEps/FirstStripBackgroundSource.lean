module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set B0 Elem Gt36 MiscBGB

/-- Graph node IIF-BG, as used by RIIE1-BD (II-F-CLOSE §2.1, S1–S7):
the complete landed background estimates on the literal V-chart first
strip. The selected background fields and raw matching-curve trace are
those of the landed theorem. The source cutoffs and coefficient retain
their original scope. -/
theorem first_strip_background_on_source {n : ℕ} (hn : 4 ≤ n) {L : ℝ} (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hL ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0, ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hL uIn
      let r := bgCommonRadius hn hL uIn
      let phi := bgCommonScalar hn hL uIn
      let g := bondiGamma D O r
      (∀ p ∈ firstStripSourceDomain n L uIn eps,
        |p.1|/3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
        O p = g p*partialV D r p ∧ O p ≤ C*|p.1|^(b0c n^2) ∧
        partialV D r p ≤ C*(|p.1|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        g p ≤ C*|p.1|^(b0c n^2)/(|p.1|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        |partialU D phi p| ≤ C*|p.1|^(-1:ℝ) ∧
        |partialV D phi p| ≤ C*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(b0c n^2+1))) ∧
      (∀ u ∈ Icc uIn (sourceConeCutoff eps),
        |partialV (B0.b0D uIn) (bgSourceScalar hn hL uIn)
            (u,NCData.vCurveEps (b0c n) L eps u)| ≤
          C*|u|^(-1/2:ℝ)*|NCData.vCurveEps (b0c n) L eps u|^(-1/2:ℝ)) := by
  obtain ⟨U,hU,hU1,hsource,E,hE,hE16,C,hC,hd⟩ := MiscBGB.iifBg hn hL
  refine ⟨U,hU,hU1,hsource,E,hE,hE16,C,hC,?_⟩
  intro eps uIn he heE huIn D O r phi g
  obtain ⟨hrows,htrace⟩ := hd eps uIn he heE huIn
  change (∀ u ∈ Icc uIn (sourceConeCutoff eps), _) at htrace
  refine ⟨?_,htrace⟩
  intro p hp
  rw [first_strip_source_eq_image (by omega : 1 ≤ n) hL] at hp
  obtain ⟨q,⟨hq,hend⟩,rfl⟩ := hp
  exact hrows q.1 q.2 ⟨hq.1,hq.2.1⟩ hq.2.2.1 hend

end CriticalCollapse.RiiEps
