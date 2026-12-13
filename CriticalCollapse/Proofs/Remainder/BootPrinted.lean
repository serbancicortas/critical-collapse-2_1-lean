module

public import CriticalCollapse.Proofs.Remainder.ExteriorEnergy
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.6: combine the pointwise estimates with the
two scalar energies, the positive-lapse comparison, and both loss
exponents of the printed estimates. The common constant is uniform
before every rectangle and epsilon. -/
theorem exterior_boot_printed (q α η M S : ℝ)
    (hη : 0 ≤ η) (hs : 0 < q+1-η) (ht : 0 < 2-α-η) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ C > 0, M ≤ C ∧
    ∀ {a b W ε : ℝ}, a ≤ b → b < 0 → -1 ≤ a → W ∈ Icc (0:ℝ) 1 → 0 ≤ ε →
    ∀ {Ω ΩE F G R : ℝ × ℝ → ℝ},
    let Q := Icc a b ×ˢ Icc 0 W
    (∀ p ∈ Q, 0 < Ω p ∧ 0 < ΩE p ∧ Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q) →
    (∀ p ∈ Q,
      |F p| ≤ M*ε*|p.1|^(q+1-η) ∧ |G p| ≤ M*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ M*ε*|p.1|^(-η) ∧ |R p| ≤ M*ε*|p.1|^(q+2-η)) →
    ∀ p ∈ Q,
      let A1 := (∫ v in (0:ℝ)..p.2, (F (p.1,v))^2)+
        ∫ u in p.1..b, ∫ v in (0:ℝ)..p.2, (1/|u|)*(F (u,v))^2
      let A2 := ∫ u in p.1..b, |u| *(G (u,p.2))^2
      A1 ≤ C*ε^2*|p.1|^(2*(q+1-η)) ∧ A2 ≤ C*ε^2*|p.1|^(2*(2-α-η)) ∧
      |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-η) ∧
      A1 ≤ C*ε^2*|p.1|^(2*(q+1-2*η)) ∧ A2 ≤ C*ε^2*|p.1|^(2*(2-α-2*η)) ∧
      |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-2*η) ∧ |R p| ≤ C*ε*|p.1|^(q+2-2*η) := by
  let s := q+1-η
  let t := 1-α-η
  have ht' : 0 < t+1 := by dsimp [t]; linarith only [ht]
  let C1 := M^2*(1+1/(2*s))
  let C2 := M^2/(2*t+2)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by
    dsimp [C2]
    exact div_nonneg (sq_nonneg M) (by linarith only [ht'])
  let C := 1+M+S*M+C1+C2
  have hSM : 0 ≤ S*M := mul_nonneg hS hM
  have hC : 0 < C := by dsimp [C]; linarith only [hM,hSM,hC1,hC2]
  have hMC : M ≤ C := by dsimp [C]; linarith only [hSM,hC1,hC2]
  refine ⟨C,hC,hMC,?_⟩
  intro a b W ε hab hb ha hW hε Ω ΩE F G R Q hsize hpoint p hp A1 A2
  have sub : Icc p.1 b ×ˢ Icc 0 p.2 ⊆ Q :=
    fun _ hz => ⟨⟨hp.1.1.trans hz.1.1,hz.1.2⟩,hz.2.1,hz.2.2.trans hp.2.2⟩
  have H := extBoot_energies_from_pointwise (M1 := M) (M2 := M) (s := s) (t := t)
    hp.1.2 hb ⟨hp.2.1,hp.2.2.trans hW.2⟩ hs ht' hM hM hε
    (fun z hz => (hpoint z (sub hz)).1) (fun z hz => (hpoint z (sub hz)).2.1)
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.1.2.trans_lt hb)]
    linarith only [ha,hp.1.1]
  obtain ⟨ho,hoe,hso,hsoe⟩ := hsize p hp
  have HL := exterior_lapse_from_log hx hε hS hM ho hoe hso hsoe (hpoint p hp).2.2.1
  have grow (k z x y : ℝ) (hk : 0 ≤ k) (hxy : x ≤ y) :
      k*x*|p.1|^z ≤ k*y*|p.1|^z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hk) (by positivity)
  have a1 : A1 ≤ C*ε^2*|p.1|^(2*(q+1-η)) := by
    apply H.1.trans
    have HH := grow (ε^2) (2*s) C1 C (sq_nonneg ε) (by
      dsimp [C]; linarith only [hM,hSM,hC2])
    convert HH using 1 <;> (try dsimp only [C1]) <;> ring
  have a2 : A2 ≤ C*ε^2*|p.1|^(2*(2-α-η)) := by
    apply H.2.trans
    have HH := grow (ε^2) (2*t+2) C2 C (sq_nonneg ε) (by
      dsimp [C]; linarith only [hM,hSM,hC1])
    convert HH using 1 <;> (try dsimp only [C2,t]) <;> ring_nf
  have a3 : |ΩE p-Ω p| ≤ C*ε*|p.1|^(q-η) := HL.trans (by
    have HH := grow ε (q-η) (S*M) C hε (by dsimp [C]; linarith only [hM,hC1,hC2])
    convert HH using 1 <;> ring)
  have a4 : |R p| ≤ C*ε*|p.1|^(q+2-η) := (hpoint p hp).2.2.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hε) (by positivity))
  have weaken {x y k : ℝ} (hxy : y ≤ x) (hk : 0 ≤ k) : k*|p.1|^x ≤ k*|p.1|^y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hxy) hk
  exact ⟨a1,a2,a3,a4,
    a1.trans (weaken (by linarith only [hη]) (by positivity)),
    a2.trans (weaken (by linarith only [hη]) (by positivity)),
    a3.trans (weaken (by linarith only [hη]) (by positivity)),
    a4.trans (weaken (by linarith only [hη]) (by positivity))⟩

/-- EXT-BOOT, EXTE-CLOSE §3.6: the two scalar energies are unchanged
when the restricted derivatives agree with the original-domain
derivatives along the common rectangle. Both variable integration
intervals, including their endpoints, stay in that rectangle. -/
theorem exterior_boot_energy_restriction {a b W : ℝ} {f g F G : ℝ × ℝ → ℝ}
    (hf : EqOn f F (Icc a b ×ˢ Icc 0 W)) (hg : EqOn g G (Icc a b ×ˢ Icc 0 W)) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 W,
    ((∫ v in (0:ℝ)..p.2, (f (p.1,v))^2)+
      ∫ u in p.1..b, ∫ v in (0:ℝ)..p.2, (1/|u|)*(f (u,v))^2) =
      ((∫ v in (0:ℝ)..p.2, (F (p.1,v))^2)+
        ∫ u in p.1..b, ∫ v in (0:ℝ)..p.2, (1/|u|)*(F (u,v))^2) ∧
    (∫ u in p.1..b, |u| *(g (u,p.2))^2) = ∫ u in p.1..b, |u| *(G (u,p.2))^2 := by
  intro p hp
  constructor
  · congr 1
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.2.1]
      intro v hv
      have hz : (p.1,v) ∈ Icc a b ×ˢ Icc 0 W := ⟨hp.1,hv.1,hv.2.trans hp.2.2⟩
      simp only [hf hz]
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.1.2]
      intro u hu
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.2.1]
      intro v hv
      have hz : (u,v) ∈ Icc a b ×ˢ Icc 0 W :=
        ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hv.1,hv.2.trans hp.2.2⟩
      simp only [hf hz]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.1.2]
    intro u hu
    have hz : (u,p.2) ∈ Icc a b ×ˢ Icc 0 W := ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hp.2⟩
    simp only [hg hz]

end CriticalCollapse.Remainder
