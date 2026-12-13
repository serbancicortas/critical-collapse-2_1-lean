module

public import CriticalCollapse.Proofs.Core239.VcCentreFacts
public import CriticalCollapse.Proofs.Vc218.Causality

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 ReadyD179 Ctr220 GtCore148

/-- Graph node CTX-VC: pinning
preserves the old cone radius, and the radius travels at speed at
most one on the new strip. Thus the actual source radius gap types
the composition, even when (17/32)δ exceeds the datum radius. -/
theorem ctxVc_coneImage {Λ α η δ ε L : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hη : 0 < η) (hηδ : η ≤ δ)
    (hδε : δ ≤ η + ε) (hF : ContDiffOn ℝ 2 F (Icc 0 η))
    (hX : X ∈ classUJ Λ F 0 η) (hG : ContDiffOn ℝ 2 G (Icc 0 δ))
    (hpin : EqOn G F (Icc 0 η)) (hGK : ckNorm 2 δ G ≤ kappa2 0 η F + 1)
    (hδ1 : δ ≤ 1) (hδ14 : δ ≤ delta14 (bigM2 Λ (kappa2 0 η F + 1)))
    (hδM : δ ≤ 1 / bigM2 Λ (kappa2 0 η F + 1))
    (hδL1 : δ ≤ deltaL1 α (max 4 (max |Λ| (kappa2 0 η F + 1 + 1))))
    (hY : Y ∈ classUJ Λ G 0 δ) (hgap : centreConeRadius X η + ε < L) :
    MapsTo (centreConeRadius Y) (Icc 0 δ) (Icc 0 L) := by
  have hδ : 0 < δ := hη.trans_le hηδ
  have hε : 0 ≤ ε := by linarith
  have hK : 1 ≤ kappa2 0 η F + 1 := by
    have : 1 ≤ kappa2 0 η F := le_max_left _ _
    linarith
  have hpin' : EqOn G F (Icc 0 (0 + η)) := by simpa only [zero_add] using hpin
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + η)) := by simpa only [zero_add] using hF
  obtain ⟨heq, _, _⟩ := C3xCont212.ctxVc_restriction hΛ hη hηδ hF' hpin' hδ14 hX hY
  have hηmem : η ∈ Icc 0 η := ⟨hη.le, le_rfl⟩
  have hrη : centreConeRadius Y η = centreConeRadius X η := heq (Inv216.cone_mem hηmem)
  -- The lower-order argument does not use a top Holder norm. The finite
  -- Holder input of centre_facts is absent in its free-C² version.
  obtain ⟨_, _, _, hr3, _, hr1, _, himg, _⟩ :=
    ctxVc_centreFacts hΛ hα hδ hδ1 hδ14 hδM hK hδL1 hG hGK hY
  have hd := hr3.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  intro v hv
  have hlo : 0 ≤ centreConeRadius Y v := (himg ⟨v, hv, rfl⟩).1
  refine ⟨hlo, ?_⟩
  by_cases hvη : v ≤ η
  · have hm := mul_sub_le_sub_of_le_deriv (m := 0) hd
      (fun t ht => by linarith [(hr1 t ht).1]) hv.1 hvη hηδ
    rw [zero_mul, hrη] at hm
    exact (by linarith : centreConeRadius Y v ≤ centreConeRadius X η).trans
      (by linarith : centreConeRadius X η ≤ L)
  · have hηv : η ≤ v := le_of_not_ge hvη
    have hm := sub_le_mul_sub_of_deriv_le (M := 1) hd
      (fun t ht => by linarith [(hr1 t ht).2]) hη.le hηv hv.2
    rw [one_mul, hrη] at hm
    linarith [hv.2]

end CriticalCollapse.Core239
