module

public import CriticalCollapse.Proofs.H4Glue.SourceGeometry

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-AREA#interior-smooth, chart propagation
(H4-CHECK L44–49,271; BRANCH-ZERO L386–404). The complete smooth
original solution and its exact field/chart identities give smoothness
of all three transformed fields on the closed-centre interior domain.
The inverse chart is polynomial; its lapse factor is smooth for V<0.
No separate transformed smoothness premise is required. -/
theorem h4Area_background_smooth_chart
    {n : ℕ} (hn : 4 ≤ n) {Λ uin : ℝ}
    {Ω r φ Ωuv ruv φuv : ℝ × ℝ → ℝ}
    (hsoluv : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.b0D uin) Ωuv ruv φuv)
    (hchart : ∀ q ∈ B0.b0D uin,
      r (B0.toUV n q)=ruv q ∧ φ (B0.toUV n q)=φuv q ∧
      Ω (B0.toUV n q)=2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*Ωuv q) :
    ContDiffOn ℝ (⊤ : ℕ∞) Ω (B0.toUV n '' B0.b0D uin) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) r (B0.toUV n '' B0.b0D uin) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ (B0.toUV n '' B0.b0D uin) := by
  let S := B0.toUV n '' B0.b0D uin
  let g := fun p : ℝ × ℝ => (p.1,-(-p.2)^(2*n))
  have hn1 : 1 ≤ n := by omega
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp only [g]; fun_prop
  have hneg : ∀ p ∈ S, p.2 < 0 := by
    intro p hp
    exact ((B0.toUV_image_b0D hn1 uin).subset hp).2.2.2
  have hsecond : ∀ p ∈ S, -(-p.2)^(2*n)=B0.b0vOfV n p.2 := by
    intro p hp
    simp only [B0.b0vOfV,abs_of_neg (hneg p hp)]
    rw [show 2*(n:ℝ)=((2*n:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hmap : MapsTo g S (B0.b0D uin) := by
    intro p hp
    obtain ⟨huin,hu,hVG,hV⟩ := (B0.toUV_image_b0D hn1 uin).subset hp
    change uin ≤ p.1 ∧ p.1 ≤ -(-p.2)^(2*n) ∧ -(-p.2)^(2*n) < 0
    rw [hsecond p hp]
    refine ⟨huin,?_,B0.b0vOfV_neg hV⟩
    apply (B0.b0Vchart_le_iff hn1 hu (B0.b0vOfV_neg hV)).1
    rw [B0.b0Vchart_b0vOfV hn1 hV]
    exact hVG
  have hinv : ∀ p ∈ S, B0.toUV n (g p)=p := by
    intro p hp
    apply Prod.ext
    · rfl
    · change B0.b0Vchart n (-(-p.2)^(2*n))=p.2
      rw [hsecond p hp,B0.b0Vchart_b0vOfV hn1 (hneg p hp)]
  have hΩuv : ContDiffOn ℝ (⊤ : ℕ∞) Ωuv (B0.b0D uin) := by
    apply contDiffOn_infty.mpr
    intro k
    exact (hsoluv (k+2) (by omega)).2.2.1.of_le (by norm_cast; omega)
  have hruv : ContDiffOn ℝ (⊤ : ℕ∞) ruv (B0.b0D uin) := by
    apply contDiffOn_infty.mpr
    intro k
    exact (hsoluv (k+2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)
  have hφuv : ContDiffOn ℝ (⊤ : ℕ∞) φuv (B0.b0D uin) := by
    apply contDiffOn_infty.mpr
    intro k
    exact (hsoluv (k+2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)
  have hweight : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2*(n:ℝ)*(-p.2)^(2*(n:ℝ)-1)) S :=
    contDiffOn_const.mul (contDiffOn_snd.neg.rpow_const_of_ne
      (fun p hp => neg_ne_zero.mpr (hneg p hp).ne))
  refine ⟨(hweight.mul (hΩuv.comp hg.contDiffOn hmap)).congr ?_,
    (hruv.comp hg.contDiffOn hmap).congr ?_,
    (hφuv.comp hg.contDiffOn hmap).congr ?_⟩
  · intro p hp
    have h := (hchart (g p) (hmap hp)).2.2
    have hs := congrArg Prod.snd (hinv p hp)
    change B0.b0Vchart n (g p).2 = p.2 at hs
    rw [hinv p hp,hs,abs_of_neg (hneg p hp)] at h
    exact h
  · intro p hp
    have h := (hchart (g p) (hmap hp)).1
    rw [hinv p hp] at h
    exact h
  · intro p hp
    have h := (hchart (g p) (hmap hp)).2.1
    rw [hinv p hp] at h
    exact h

end CriticalCollapse.H4Glue
