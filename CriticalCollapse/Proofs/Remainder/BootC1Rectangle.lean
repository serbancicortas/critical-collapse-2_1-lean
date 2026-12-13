module

public import CriticalCollapse.Proofs.Remainder.BootRectangle
public import CriticalCollapse.Proofs.Remainder.BootPrinted
public import CriticalCollapse.Proofs.Remainder.BootCutoff
public import CriticalCollapse.Proofs.Remainder.ExteriorC1Assembly

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT and EXT-C1, EXTE-CLOSE §§3.2–3.6. Complete analytical
consequences on the common rectangle from its size and incoming
edge estimates. The characteristic cutoff, all four weighted
pointwise estimates, both energies, lapse comparison, and both
loss forms of the C1 estimates are proved together. -/
theorem exterior_boot_c1_rectangle
    (q α η S CD B0 Λ : ℝ)
    (hq : η ≤ q) (hq1 : q ≤ 1) (hη : 0 < η)
    (ht : η < 2-α) (hqa : 1 < q+α)
    (hS : 0 < S) (hCD : 0 < CD) (hB0 : 0 < B0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∃ C > 0, ∃ KC > 0,
    ∀ {a b W ε : ℝ}, a < b → b < 0 → |a| ≤ U → W ∈ Ioc (0:ℝ) 1 →
    ε ∈ Ioo (0:ℝ) ε₀ → |b|^(-2*ε) = 4 →
    ∀ {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let Q := Icc a b ×ˢ Icc 0 W
    IsDoubleNullSolution 2 Λ Q Ω r φ → IsDoubleNullSolution 2 Λ Q ΩE rE φE →
    (∀ p ∈ Q,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |r p| ≤ S*|p.1| ∧ rE p ≤ S*|p.1| ∧ |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧
      |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
      |partialV Q r p| ≤ S*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ S*|p.1|^(q+2) ∧
      0 ≤ partialV Q rE p ∧
      |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV Q φ p| ≤ S*|p.1|^(q+1) ∧ |partialV Q φE p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (ΩE p)) p| ≤ S*|p.1|^(q+1)) →
    rE (b,0) = r (b,0) →
    (∀ u ∈ Icc a b,
      |partialU Q φE (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ B0*ε*|u|^(-η)) →
    let F := fun p => partialV Q φE p-(1-ε)*partialV Q φ p
    let G := fun p => partialU Q φE p-(1-ε)*partialU Q φ p
    let R := fun p => partialV Q rE p-partialV Q r p
    (∀ p ∈ Q,
      |F p| ≤ C*ε*|p.1|^(q+1-η) ∧ |G p| ≤ C*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ C*ε*|p.1|^(-η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-η)) ∧
    (∀ p ∈ Q,
      let A1 := (∫ v in (0:ℝ)..p.2, (F (p.1,v))^2)+
        ∫ u in p.1..b, ∫ v in (0:ℝ)..p.2, (1/|u|)*(F (u,v))^2
      let A2 := ∫ u in p.1..b, |u| *(G (u,p.2))^2
      A1 ≤ C*ε^2*|p.1|^(2*(q+1-η)) ∧ A2 ≤ C*ε^2*|p.1|^(2*(2-α-η)) ∧
      |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-η) ∧
      A1 ≤ C*ε^2*|p.1|^(2*(q+1-2*η)) ∧ A2 ≤ C*ε^2*|p.1|^(2*(2-α-2*η)) ∧
      |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-2*η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-2*η)) ∧
    ∀ p ∈ Q,
      (|rE p-r p| ≤ KC*ε*|p.1|^(q+2-η) ∧
      |partialU Q rE p-partialU Q r p| ≤ KC*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
      |G p| ≤ KC*ε*|p.1|^(1-α-η) ∧ |F p| ≤ KC*ε*|p.1|^(q+1-η)) ∧
      (|rE p-r p| ≤ KC*ε*|p.1|^(q+2-2*η) ∧
      |partialU Q rE p-partialU Q r p| ≤ KC*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
      |G p| ≤ KC*ε*|p.1|^(1-α-2*η) ∧ |F p| ≤ KC*ε*|p.1|^(q+1-2*η)) := by
  obtain ⟨U,hU,hU1,M,hM,HB⟩ :=
    exterior_boot_rectangle q α η S 1 CD B0 Λ hq hq1 hη (by linarith only [ht,hη])
      hqa hS (by norm_num) hCD hB0
  obtain ⟨ε₀,hε₀,hε₀1,Hε⟩ := exterior_boot_terminal_small η hη
  obtain ⟨C,hC,hMC,HP⟩ :=
    exterior_boot_printed q α η M S hη.le (by linarith only [hq]) (sub_pos.mpr ht) hM.le hS.le
  obtain ⟨KC,hKC,HC⟩ := extC1_from_source_estimates (Λ := Λ) hS.le hM.le hCD.le
    (by linarith only [hq,hη] : -1 ≤ q) hq1 ⟨hη.le,hq.trans hq1⟩
  refine ⟨U,hU,hU1,ε₀,hε₀,hε₀1,C,hC,KC,hKC,?_⟩
  intro a b W ε hab hb haU hW hε hchoice Ω r φ ΩE rE φE Q h he hsize hcorner hzero F G R
  have he01 : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.le.trans hε₀1⟩
  have hsmall : |b|^η ≤ 1*ε := by simpa only [one_mul] using Hε ε hε b hb hchoice
  have ha : -1 ≤ a := by linarith only [neg_abs_le a,haU,hU1]
  have H := HB hab hb haU hW he01 hsmall h he hsize hcorner hzero
  have Hsize (p : ℝ × ℝ) (hp : p ∈ Q) : Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |r p| ≤ S*|p.1| := ⟨(hsize p hp).1,(hsize p hp).2.1,(hsize p hp).2.2.1⟩
  have Hprinted := HP (Ω := Ω) (ΩE := ΩE) (F := F) (G := G) (R := R)
    hab.le hb ha ⟨hW.1.le,hW.2⟩ hε.1.le
    (fun p hp => ⟨h.2.2.2.2.2.1 p hp,he.2.2.2.2.2.1 p hp,(Hsize p hp).1,(Hsize p hp).2.1⟩) H
  refine ⟨?_,Hprinted,HC a b W ε α hab hb ha hW hε.1.le Ω r φ ΩE rE φE h he
    Hsize hcorner (fun u hu => (hzero u hu).2.1) H⟩
  intro p hp
  have widen (x : ℝ) : M*ε*|p.1|^x ≤ C*ε*|p.1|^x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hε.1.le) (by positivity)
  obtain ⟨h1,h2,h3,h4⟩ := H p hp
  exact ⟨h1.trans (widen _),h2.trans (widen _),h3.trans (widen _),h4.trans (widen _)⟩

end CriticalCollapse.Remainder
