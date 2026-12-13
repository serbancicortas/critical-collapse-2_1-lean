module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedEnergy
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.RiiEps.RealBulk

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull MeasureTheory EpsChainB

/-- RR-64-B §3.5. For the real-index first strip the raw (B1-A1) and
(B1-A2) inequalities transfer to the corresponding actual corrected
test past and horizontal segment. The latter keeps its original
coefficient and exponent. -/
theorem rr64b1_realFirstStripCorrectedEnergy {a b uIn t β K α m : ℝ}
    {H : ℝ → ℝ} {f : ℝ × ℝ → ℝ} (hab : a < b) (ht : t < 0)
    (hβ : 0 < β) (hK : 0 < K) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hLow : ∀ V ∈ Icc a b, (1/2:ℝ) ≤ Real.exp (-H V))
    (hHigh : ∀ V ∈ Icc a b, Real.exp (-H V) ≤ 2) :
    let Vc := fun u : ℝ => -(K*|u|^β)
    let uc := fun V : ℝ => -(|V|/K)^(1/β)
    let P := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ Vc q.1 ≤ q.2 ∧ q.2 ≤ Vc t}
    let g := RrChainB.renormalizedV H b
    let w := fun q : ℝ × ℝ => (q.1,Function.invFunOn g (Icc a b) q.2)
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    UniqueDiffOn ℝ P → MapsTo Prod.snd P (Icc a b) → ContDiffOn ℝ 1 f P →
    ∀ p ∈ P,
      let qPast := {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uc p.2) ∧ Vc q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      ((∫ V in Vc p.1..p.2, (partialV P f (p.1,V))^2) +
        (∫ q in qPast, |q.1|⁻¹*(partialV P f q)^2 ∂(volume.prod volume)) ≤
          (1/2:ℝ)*|p.1|^(RiiEps.energyOne m)) →
      ((∫ u in p.1..uc p.2, |u|^α*(partialU P f (u,p.2))^2) ≤
          (1/2:ℝ)*|p.1|^(RiiEps.energyTwo m)) →
      (∫ V in g (Vc p.1)..g p.2, (partialV E (f ∘ w) (p.1,V))^2) +
        (∫ q in F '' qPast, |q.1|⁻¹*(partialV E (f ∘ w) q)^2 ∂(volume.prod volume)) ≤
          |p.1|^(RiiEps.energyOne m) ∧
      (∫ u in p.1..uc p.2, |u|^α*(partialU E (f ∘ w) (u,g p.2))^2) ≤
          (1/2:ℝ)*|p.1|^(RiiEps.energyTwo m) := by
  intro Vc uc P g w F E hP hMap hf p hp qPast hA₁ hA₂
  obtain ⟨s,⟨hs,he⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hp
  have hsT : s < 0 := hs.2.trans_lt ht
  have huC : uc p.2 = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ hsT he
  have hseg : ∀ u ∈ Icc p.1 (uc p.2), (u,p.2) ∈ P := by
    rw [huC]
    exact (realFirstStrip_horizontal ht hK hβ hp hs he).2
  have hu (u : ℝ) (hu : u ∈ Icc p.1 (uc p.2)) : u < 0 := (hseg u hu).2.1.trans_lt ht
  have hBase : Continuous Vc :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hβ.le))).neg
  have hPo (u : ℝ) (hu : u ∈ Icc p.1 (uc p.2)) (V : ℝ)
      (hV : V ∈ Icc (Vc u) p.2) : (u,V) ∈ P := by
    have hpU := hseg u hu
    exact ⟨hpU.1,hpU.2.1,hV.1,hV.2.trans hpU.2.2.2⟩
  have hWeight : ContinuousOn (fun u : ℝ => |u|⁻¹) (Icc p.1 (uc p.2)) :=
    continuous_abs.continuousOn.inv₀ (fun u hm => (abs_pos.mpr (hu u hm).ne).ne')
  have hE := rr64b1_correctedEnergy (H := H) (weight := fun u : ℝ => |u|⁻¹)
    (incoming := fun u : ℝ => |u|^α) hab (show p.1 ≤ uc p.2 by rw [huC]; exact hs.1)
    hH hP hMap hf hBase (hMap hp) (fun u hu => (hseg u hu).2.2.1) hPo hLow hHigh hWeight
    (fun _ _ => by positivity)
  exact ⟨hE.1.trans ((mul_le_mul_of_nonneg_left hA₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)),
    hE.2.trans_le hA₂⟩

end CriticalCollapse.RrChainD
