module

public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseJet
public import CriticalCollapse.Proofs.Remainder.ExteriorSecondRadius
public import CriticalCollapse.Proofs.Remainder.ScalarSourceAssembly

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1: all three second-order differences
from physical size and first-order rows. Edge estimates and all three
transport/source calculations are internal. This analytic assembly keeps
the source scalar correction and does not assume a second scalar difference. -/
theorem extD2_from_physical_first_order {S KC DB Λ q α η : ℝ}
    (hS : 0 < S) (hKC : 0 < KC) (hDB : 0 ≤ DB)
    (hq : 0 ≤ q) (hα : α ≤ 2) (hη : η ∈ Icc (0:ℝ) 1) (hηq : η ≤ q) :
    ∃ KD > 0, ∀ a b W ε : ℝ,
      a < b → b < 0 → -1 ≤ a → W ∈ Ioc (0:ℝ) 1 →
      ε ∈ Icc (0:ℝ) 1 → |b|^η ≤ ε →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ →
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE →
      let Q := Icc a b ×ˢ Icc 0 W
      (∀ p ∈ Q,
      (S⁻¹*|p.1| ≤ r p ∧ |r p| ≤ S*|p.1| ∧
      S⁻¹*|p.1| ≤ rE p ∧ |rE p| ≤ S*|p.1| ∧
      |partialU (Q) r p| ≤ S ∧ |partialU (Q) rE p| ≤ S ∧
      |partialV (Q) r p| ≤ S*|p.1|^((q+1)+1) ∧
      |partialV (Q) rE p| ≤ S*|p.1|^((q+1)+1) ∧
      |partialV (Q) (partialV (Q) r) p| ≤ S*|p.1|^(2*(q+1)+1) ∧
      |partialV (Q) (partialV (Q) rE) p| ≤ S*|p.1|^(2*(q+1)+1) ∧
      |partialV (Q) φ p| ≤ S*|p.1|^(q+1) ∧
      |partialV (Q) φE p| ≤ S*|p.1|^(q+1) ∧
      |partialV (Q) (partialV (Q) φ) p| ≤ S*|p.1|^(2*(q+1)) ∧
      |partialU (Q) φ p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialU (Q) φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |Ω p| ≤ S*|p.1|^((q+1)-1) ∧ |ΩE p| ≤ S*|p.1|^((q+1)-1)) ∧
      |partialV (Q) (fun z => Real.log (Ω z)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV (Q) (fun z => Real.log (ΩE z)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV (Q) (partialV (Q) φE) p| ≤ S*|p.1|^(2*(q+1))) →
      (∀ p ∈ Q,
        |rE p-r p| ≤ KC*ε*|p.1|^(q+2-η) ∧
        |partialU Q rE p-partialU Q r p| ≤ KC*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ KC*ε*|p.1|^(1-α-η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ KC*ε*|p.1|^(q+1-η)) →
      (∀ p ∈ Q,
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ DB*ε*|p.1|^(q+1-η) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ DB*ε*|p.1|^(1-α-η) ∧
        |Real.log (ΩE p)-Real.log (Ω p)| ≤ DB*ε*|p.1|^(-η) ∧
        |partialV Q rE p-partialV Q r p| ≤ DB*ε*|p.1|^(q+2-η)) →
      ∀ p ∈ Q,
        |partialV Q (fun z => Real.log (ΩE z)) p-partialV Q (fun z => Real.log (Ω z)) p| ≤
          KD*ε*|p.1|^(q+1-η) ∧
        |partialV Q (partialV Q rE) p-partialV Q (partialV Q r) p| ≤ KD*ε*|p.1|^(2*(q+1)+1-η) ∧
        |partialV Q (partialV Q φE) p-(1-ε)*partialV Q (partialV Q φ) p| ≤ KD*ε*|p.1|^(2*(q+1)-η) := by
  let D0 := 1+DB+S*DB
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hDB0 : DB ≤ D0 := by dsimp [D0]; nlinarith only [hS.le,hDB]
  have hL0 : S*DB ≤ D0 := by dsimp [D0]; linarith
  let KO := 2*S+2*S*D0+2*S^2+|Λ| *D0/2
  have hKO : 0 < KO := by dsimp [KO]; positivity
  let D1 := 1+DB+KC+KO
  have hD1 : 0 ≤ D1 := by dsimp [D1]; positivity
  have hDB1 : DB ≤ D1 := by dsimp [D1]; linarith
  have hKC1 : KC ≤ D1 := by dsimp [D1]; linarith
  have hKO1 : KO ≤ D1 := by dsimp [D1]; linarith
  obtain ⟨KR,hKR,HR⟩ := extD2_radius_from_estimates hS.le hD1
  let D2 := 1+KC+DB+KR+S*DB
  have hD2 : 0 ≤ D2 := by dsimp [D2]; positivity
  have hKC2 : KC ≤ D2 := by dsimp [D2]; nlinarith only [hKC.le,hDB,hKR.le,hS.le]
  have hDB2 : DB ≤ D2 := by dsimp [D2]; nlinarith only [hKC.le,hDB,hKR.le,hS.le]
  have hKR2 : KR ≤ D2 := by dsimp [D2]; nlinarith only [hKC.le,hDB,hKR.le,hS.le]
  have hL2 : S*DB ≤ D2 := by dsimp [D2]; linarith
  obtain ⟨KF,hKF,HF⟩ := extD2_scalar_from_physical_estimates (Λ := Λ)
    hS hD2 (by positivity : 0 ≤ 2*S) (by norm_num : (0:ℝ) ≤ 1)
  let KD := 1+KO+KR+KF
  have hKD : 0 < KD := by dsimp [KD]; positivity
  have hOK : KO ≤ KD := by dsimp [KD]; linarith
  have hRK : KR ≤ KD := by dsimp [KD]; linarith
  have hFK : KF ≤ KD := by dsimp [KD]; linarith
  refine ⟨KD,hKD,?_⟩
  intro a b W ε hab hb ha hW heps hsmall Ω r φ ΩE rE φE hs3 he3 Q jets hC1 hPoint
  have hsmall' : |b|^η ≤ 1*ε := by simpa only [one_mul] using hsmall
  have lower {O R F : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 3 Λ Q O R F) :
      IsDoubleNullSolution 2 Λ Q O R F :=
    ⟨by norm_num,h.2.1,h.2.2.1.of_le (by norm_num),h.2.2.2.1.of_le (by norm_num),
      h.2.2.2.2.1.of_le (by norm_num),h.2.2.2.2.2⟩
  have hs := lower hs3
  have he := lower he3
  have hx (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have grow {z A B t : ℝ} (hAB : A ≤ B) (hh : |z| ≤ A*ε*t) (ht : 0 ≤ t) : |z| ≤ B*ε*t :=
    hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB heps.1) ht)
  have first (p : ℝ × ℝ) (hp : p ∈ Q) :
      (|rE p-r p| ≤ KC*ε*|p.1|^(q+2-η) ∧
      |partialU (Q) rE p-partialU (Q) r p| ≤
        KC*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
      |partialU (Q) φE p-(1-ε)*partialU (Q) φ p| ≤ KC*ε*|p.1|^(1-α-η) ∧
      |partialV (Q) φE p-(1-ε)*partialV (Q) φ p| ≤ KC*ε*|p.1|^(q+1-η)) ∧
      (|partialV (Q) φE p-(1-ε)*partialV (Q) φ p| ≤ DB*ε*|p.1|^(q+1-η) ∧
      |partialU (Q) φE p-(1-ε)*partialU (Q) φ p| ≤ DB*ε*|p.1|^(1-α-η) ∧
      |ΩE p-Ω p| ≤ (S*DB)*ε*|p.1|^(q-η) ∧
      |partialV (Q) rE p-partialV (Q) r p| ≤ DB*ε*|p.1|^(q+2-η)) := by
    have hc := hC1 p hp
    have bp := hPoint p hp
    have hL : |ΩE p-Ω p| ≤ (S*DB)*ε*|p.1|^(q-η) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hO,hOE⟩ := (jets p hp).1
      apply exterior_lapse_from_log (hx p hp) heps.1 hS.le hDB
        (hs.2.2.2.2.2.1 p hp) (he.2.2.2.2.2.1 p hp)
      · simpa only [add_sub_cancel_right,abs_of_pos (hs.2.2.2.2.2.1 p hp)] using hO
      · simpa only [add_sub_cancel_right,abs_of_pos (he.2.2.2.2.2.1 p hp)] using hOE
      · exact bp.2.2.1
    exact ⟨hc,bp.1,bp.2.1,hL,bp.2.2.2⟩
  have edgeL : ∀ v ∈ Icc 0 (W),
      |partialV (Q) (fun z => Real.log (ΩE z)) (b,v)-
        partialV (Q) (fun z => Real.log (Ω z)) (b,v)| ≤ 2*S*|b|^(q+1) := by
    intro v hv
    have hp : (b,v) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hv⟩
    have hj := jets (b,v) hp
    have tri := abs_sub_le (partialV (Q) (fun z => Real.log (ΩE z)) (b,v)) 0
      (partialV (Q) (fun z => Real.log (Ω z)) (b,v))
    simp only [sub_zero,zero_sub,abs_neg] at tri
    exact tri.trans (by linarith only [hj.2.1,hj.2.2.1])
  have HLO := extD2_lapse_from_estimates hab hb ha
    (by linarith only [hηq] : 0 ≤ (q+1)-1-η) hα hη.1 heps hS.le hD0
    (by positivity : 0 ≤ 2*S) (by norm_num : (0:ℝ) ≤ 1) hsmall' hs he
    (fun p hp => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,_,_,hu,huE,_⟩ := (jets p hp).1
      exact ⟨huE,hu,hv⟩)
    (fun p hp => by
      have hb := (first p hp).2
      refine ⟨grow hDB0 hb.1 (by positivity),grow hDB0 hb.2.1 (by positivity),?_⟩
      convert grow hL0 hb.2.2.1 (by positivity) using 1 <;> congr 1 <;> ring) edgeL
  have hLO (p : ℝ × ℝ) (hp : p ∈ Q) :
      |partialV (Q) (fun z => Real.log (ΩE z)) p-
        partialV (Q) (fun z => Real.log (Ω z)) p| ≤ KO*ε*|p.1|^(q+1-η) := by
    simpa only [show Icc a (b) ×ˢ Icc 0 (W) = Q from rfl,KO,mul_one] using HLO p hp
  have HRA := HR a (b) (W) Λ (q+1) η ε hb ha (by linarith only [hq]) hη.1 heps
    Ω r φ ΩE rE φE hs he
    (fun p hp => by
      obtain ⟨_,hr,_,_,_,_,hrv,_,_,_,hfv,hfvE,_⟩ := (jets p hp).1
      exact ⟨(jets p hp).2.2.1,hrv,hr,hfvE,hfv⟩)
    (fun p hp => by
      have hh := first p hp
      refine ⟨?_,grow hKO1 (hLO p hp) (by positivity),?_,grow hDB1 hh.2.1 (by positivity)⟩
      · convert grow hDB1 hh.2.2.2.2 (by positivity) using 1 <;> congr 1 <;> ring
      · convert grow hKC1 hh.1.1 (by positivity) using 1 <;> congr 1 <;> ring)
  have hRA (p : ℝ × ℝ) (hp : p ∈ Q) :
      |partialV (Q) (partialV (Q) rE) p-partialV (Q) (partialV (Q) r) p| ≤
        KR*ε*|p.1|^(2*(q+1)+1-η) := by
    simpa only [show Icc a (b) ×ˢ Icc 0 (W) = Q from rfl] using HRA p hp
  have edgeF : ∀ v ∈ Icc 0 (W),
      |partialV (Q) (partialV (Q) φE) (b,v)-
        (1-ε)*partialV (Q) (partialV (Q) φ) (b,v)| ≤ 2*S*|b|^(2*(q+1)) := by
    intro v hv
    have hp : (b,v) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hv⟩
    have hj := jets (b,v) hp
    have hbg := hj.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith only [heps.2])]; linarith only [heps.1]
    have hbnd := mul_le_mul hm hbg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [← abs_mul,one_mul] at hbnd
    have tri := abs_sub_le (partialV (Q) (partialV (Q) φE) (b,v)) 0
      ((1-ε)*partialV (Q) (partialV (Q) φ) (b,v))
    simp only [sub_zero,zero_sub,abs_neg] at tri
    exact tri.trans (by linarith only [hj.2.2.2,hbnd])
  have HSC := HF a (b) (W) (q+1) α η ε hab hb hW ha (by linarith only [hq]) hα hη.1
    (by linarith only [hq,hη.2] : 0 ≤ 2*(q+1)-1/2-η) heps hsmall'
    Ω r φ ΩE rE φE hs3 he3
    (fun p hp => (jets p hp).1)
    (fun p hp => by
      have hh := first p hp
      refine ⟨?_,?_,?_,grow hKR2 (hRA p hp) (by positivity),grow hDB2 hh.2.1 (by positivity),
        grow hDB2 hh.2.2.1 (by positivity),?_⟩
      · convert grow hKC2 hh.1.1 (by positivity) using 1 <;> congr 1 <;> ring
      · apply grow hKC2 hh.1.2.1
        have hv := hp.2.1
        positivity
      · convert grow hDB2 hh.2.2.2.2 (by positivity) using 1 <;> congr 1 <;> ring
      · convert grow hL2 hh.2.2.2.1 (by positivity) using 1 <;> congr 1 <;> ring) edgeF
  intro p hp
  have hLog := grow hOK (hLO p hp) (by positivity)
  have hRadius := grow hRK (hRA p hp) (by positivity)
  have hSC : |partialV (Q) (partialV (Q) φE) p-
      (1-ε)*partialV (Q) (partialV (Q) φ) p| ≤ KF*ε*|p.1|^(2*(q+1)-η) := by
    simpa only [show Icc a (b) ×ˢ Icc 0 (W) = Q from rfl] using HSC p hp
  have hScalar := grow hFK hSC (by positivity)
  exact ⟨hLog,hRadius,hScalar⟩

end CriticalCollapse.Remainder
