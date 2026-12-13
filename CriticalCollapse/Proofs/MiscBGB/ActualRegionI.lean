module

public import CriticalCollapse.Proofs.MiscBGB.U9Closed
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem Ri211

/-- IIF-BG / S2-K20 actual Region I adapter (RR-63A-CLOSE section 7,
II-F-CLOSE section 2.1): the complete U9 and BG-STRIP constructions give
the source background's own within-domain radius, lapse and scalar rows
on the enlarged Region I. No comparison field or identification premise
is assumed. The coefficient and cone cutoff precede every cone and point. -/
theorem bgSource_regionI_bounds {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let D := regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
      let O := bgSourceLapse hn hΛ uIn
      let r := bgSourceRadius hn hΛ uIn
      let phi := bgSourceScalar hn hΛ uIn
      ∀ p ∈ D,
        1 / 4 ≤ partialV D r p ∧ partialV D r p ≤ 3 / 4 ∧
        1 / 4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3 / 4 ∧
        (p.2 - p.1) / 4 ≤ r p ∧ r p ≤ 3 * (p.2 - p.1) / 4 ∧
        O p ≤ C * (|p.1| / |p.2|) ^ (b0c n ^ 2) ∧
        O p / partialV D r p ≤ C * (|p.1| / |p.2|) ^ (b0c n ^ 2) ∧
        |partialU D phi p| ≤ C / |p.1| ∧
        |partialV D phi p| ≤ C * |p.1 * p.2| ^ (-1 / 2 : ℝ) := by
  obtain ⟨C0,_,C,hC,U,hU,hU1,hUS,e,_,_,_,H⟩ := u9Bg hn hΛ
  refine ⟨C,hC,U,hU,hU1,hUS,?_⟩
  intro uIn huIn hcut D O r phi p hp
  obtain ⟨Ox,rx,phix,HS,_,HID⟩ :=
    H 0 uIn (by norm_num) (by norm_num) huIn hcut (b0c n) (Or.inl rfl)
  obtain ⟨hO,hr,hphi,_⟩ := HID rfl
  have hru := Calc.partialU_congr hr hp
  have hrv := Calc.partialV_congr hr hp
  have hpu := Calc.partialU_congr hphi hp
  have hpv := Calc.partialV_congr hphi hp
  have hbase := HS.2.2.2.2.2.2.1 p hp
  have hL0 := (HS.2.2.2.2.2.2.2.2.1.1 p hp).1
  have hscalar := HS.2.2.2.2.2.2.2.2.1.2.1 p hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hrv] using hL0.1
  · simpa only [hrv] using hL0.2.1
  · simpa only [hru] using hL0.2.2.1
  · simpa only [hru] using hL0.2.2.2.1
  · simpa only [hr hp] using hL0.2.2.2.2.1
  · simpa only [hr hp] using hL0.2.2.2.2.2.1
  · simpa only [hO hp] using hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa only [hO hp,hrv] using hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · simpa only [hpu] using hscalar.1
  · simpa only [hpv,neg_div] using hscalar.2.1

end CriticalCollapse.MiscBGB
