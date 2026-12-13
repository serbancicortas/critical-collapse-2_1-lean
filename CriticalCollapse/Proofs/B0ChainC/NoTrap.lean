module

public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Model.HasTrappedCircle

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem

section
variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hVflat hB0SOL hB0EXTPOS

/-- Graph node B0-NOTRAP (BRANCH-ZERO L.573-575): the frozen within-domain
outgoing derivative is strictly positive everywhere, including the centre and
both outer edges. The complete SOL and EXTPOS inputs give MONO and the
actual gauge internally. -/
theorem b0Notrap_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ∀ p ∈ D, 0 < partialV D (gaugeRadius n uIn V0 r) p := by
  intro D p hp
  have hV0 := hVflat.1.trans_le hVflat.2
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0SOL
  have hPaper := paperChart_solutionAndPartialV hn huIn hV0 hB0SOL.1
  have hpos : ∀ q ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r q := by
    intro q hq
    by_cases hneg : q.2 < 0
    · have him : q ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D (by omega)]
        exact ⟨hq.1,hq.2.1,hq.2.2.1,hneg⟩
      obtain ⟨a,ha,rfl⟩ := him
      have hJ := (CovRootA.centreChartJacobian hn ha.2.2).1
      have hv : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) a :=
        lt_of_lt_of_le (by norm_num) (hMono a ha).2.1
      rw [hPaper.2 a ha] at hv
      exact (div_pos_iff.mp hv).resolve_right (fun h => (not_lt_of_ge hJ.le) h.2) |>.1
    · have he : regionExt uIn V0 ⊆ b0P n uIn V0 := fun q hq =>
        ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
      have hqe : q ∈ regionExt uIn V0 :=
        ⟨hq.1,hq.2.1,le_of_not_gt hneg,hq.2.2.2⟩
      have hEq : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
        ext q
        simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
        tauto
      have hUD : UniqueDiffOn ℝ (regionExt uIn V0) := by
        rw [hEq]
        exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
      have hd := Model2.partialV_subset he hUD hqe
        (hB0SOL.1.2.2.2.1.differentiableOn (by norm_num) q hq)
      rw [← hd]
      exact (hB0EXTPOS q hqe).2.trans_le (hB0EXTPOS q hqe).1
  obtain ⟨hR,hr,_,_⟩ := gaugeReparam_of_inputs (Ω2 := Ω2) (φ := φ)
    huIn hVflat hFF hn
  change p ∈ gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0) at hp
  rw [hR.image] at hp
  obtain ⟨q,hq,hqp⟩ := hp
  have hsub : b0P n uIn Vflat ⊆ b0P n uIn V0 := fun q hq =>
    ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hVflat.2⟩
  have hUD := CovRootA.uniqueDiffOn_b0P hn (uIn := uIn) hVflat.1
  have hv := (partials_r_of_reparam hR (by norm_num) hUD
    ((hB0SOL.1.2.2.2.1.mono hsub).of_le (by norm_num)) hr hq).2
  have hres := Model2.partialV_subset hsub hUD hq
    (hB0SOL.1.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))
  rw [hres] at hv
  rw [← hqp,hv]
  exact mul_pos (hR.hg.symm.derivWithin_pos (by norm_num)
    (hR.hg.mapsTo (hR.sub hq).2)) (hpos q (hsub hq))

/-- Graph node B0-NOTRAP (BRANCH-ZERO L.573-575):
strict outgoing positivity excludes the formalized trapped-circle predicate. -/
theorem b0Notrap_noTrappedCircle_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ¬ HasTrappedCircle D (gaugeRadius n uIn V0 r) := by
  intro D
  rintro ⟨p,hp,hneg⟩
  exact (b0Notrap_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS p hp).not_gt hneg

end
end CriticalCollapse.B0ChainC
