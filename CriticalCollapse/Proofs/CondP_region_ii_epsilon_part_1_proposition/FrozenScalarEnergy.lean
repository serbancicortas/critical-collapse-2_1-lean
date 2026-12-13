module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenEnergyReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenNullReadings
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.B0x287.Radius

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem EpsChainB NCData RiiEps FirstStripCorrected

set_option autoImplicit false

/-- The scalar differences in the two frozen power charts are the integrands
of the fixed energy estimates on the whole integration triangle. -/
theorem firstStrip_frozenScalarEnergy {n : ℕ} (hn : 4 ≤ n) {Λ a ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he₁ : ε < 1)
    {D Db P : Set (ℝ × ℝ)} {φe φ φB φPower : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1-ε)*b0c n)^2) :
    let c := b0c n
    let d := cEps c ε
    let S := RrChainC.firstStrip c Λ a ε
    let F := fun p : ℝ × ℝ => (p.1, coordVEpsMap c ε p.2)
    let T₁ := F '' S
    let Φ := fun q : ℝ × ℝ => φe (q.1, b0vOfV n q.2)
    let Vc := fun u => coordV n (vCurve d Λ u)
    let Uc := fun v => uCurve d Λ (b0vOfV n v)
    let Pφ := fun q : ℝ × ℝ =>
      partialV T₁ φPower (F (q.1,b0vOfV n q.2)) - (1-ε)*partialV P φB q
    let Qφ := fun q : ℝ × ℝ =>
      partialU T₁ φPower (F (q.1,b0vOfV n q.2)) - (1-ε)*partialU P φB q
    S ⊆ D → S ⊆ Db → toUV n '' S ⊆ P →
    UniqueDiffOn ℝ S → UniqueDiffOn ℝ D → UniqueDiffOn ℝ Db → UniqueDiffOn ℝ P →
    ContDiffOn ℝ 2 φe D → ContDiffOn ℝ 2 φ Db → ContDiffOn ℝ 2 φB P →
    EqOn (φB ∘ toUV n) φ S → EqOn (φPower ∘ F) φe S →
    ∀ p ∈ S,
      let V := coordV n p.2
      differenceEnergyV n c Λ a ε Φ φB (toUV n p) =
        (∫ y in Vc p.1..V, Pφ (p.1,y)^2) +
          (∫ x in p.1..Uc V, ∫ y in Vc x..V, |x|⁻¹*Pφ (x,y)^2) ∧
      differenceEnergyU n c Λ a ε Φ φB (toUV n p) =
        ∫ x in p.1..Uc V, |x|^(c^2)*Qφ (x,V)^2 := by
  intro c d S F T₁ Φ Vc Uc Pφ Qφ hSD hSB hTP hS hD hDb hP hφe hφ hφB hBgEq hφEq p hp V
  have hEnd : Rrx294.epsilonSeam c Λ ε < 0 :=
    vCurveEps_neg c Λ ε (uEps ε) hΛ
      (mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)).ne' (uEps_neg he)
  have hNeg : ∀ x ∈ S, x.2 < 0 := fun x hx => hx.2.trans_lt hEnd
  have hT : firstStripV n c Λ a ε = toUV n '' S := rfl
  have hScaled : EqOn ((fun q => (1-ε)*φB q) ∘ toUV n) (fun q => (1-ε)*φ q) S :=
    fun x hx => congrArg ((1-ε)*·) (hBgEq hx)
  have hread (x : ℝ × ℝ) (hx : x ∈ S) := firstStrip_frozenFieldReadings hn hb hNeg hSD hSB
    hS hD hDb hP hφe (contDiffOn_const.mul hφB) (contDiffOn_const.mul hφ) hScaled hTP hφEq x hx
  have hV : EqOn (differenceV (firstStripV n c Λ a ε) n ε Φ (fun q => (1-ε)*φB q)) Pφ
      (firstStripV n c Λ a ε) := by
    rw [hT]
    rintro _ ⟨x,hx,rfl⟩
    have hq := hTP (mem_image_of_mem (toUV n) hx)
    have h := (hread x hx).2.1
    rw [GT03.partialV_const_mul _ (hP _ hq) (hφB.differentiableOn (by norm_num) _ hq)] at h
    simpa only [Pφ,toUV,b0vOfV_b0Vchart hn (hNeg x hx)] using h
  have hU : EqOn (differenceU (firstStripV n c Λ a ε) Φ (fun q => (1-ε)*φB q)) Qφ
      (firstStripV n c Λ a ε) := by
    rw [hT]
    rintro _ ⟨x,hx,rfl⟩
    have hq := hTP (mem_image_of_mem (toUV n) hx)
    have h := (hread x hx).1
    rw [← (hread x hx).2.2.2.1, ← (hread x hx).2.2.2.2,
      GT03.partialU_const_mul _ (hP _ hq) (hφB.differentiableOn (by norm_num) _ hq)] at h
    simpa only [Qφ,toUV,b0vOfV_b0Vchart hn (hNeg x hx)] using h
  exact firstStrip_frozenEnergyReadings hn hΛ he he₁ (hT ▸ mem_image_of_mem (toUV n) hp) hV hU

end CriticalCollapse.Cond
