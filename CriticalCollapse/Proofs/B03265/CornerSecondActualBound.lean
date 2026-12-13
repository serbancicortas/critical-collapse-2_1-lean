module

public import CriticalCollapse.Proofs.B03265.CornerSecondRows
public import CriticalCollapse.Proofs.B03265.CornerSecondBound

@[expose] public section
namespace CriticalCollapse.B03265
open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, order-two lower sources: the two AXC2b sources involve only
second radius jets and first scalar jets. -/
theorem bnc0903_secondSources_bound {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {H F : ℝ}
    (hH : 0 ≤ H) (_hF : 0 ≤ F)
    (hUU : |partialU D (partialU D r) z| ≤ H)
    (hUV : |partialU D (partialV D r) z| ≤ H)
    (hVU : |partialV D (partialU D r) z| ≤ H)
    (hVV : |partialV D (partialV D r) z| ≤ H)
    (hP : |partialU D φ z| ≤ F) (hQ : |partialV D φ z| ≤ F) :
    |axc2bL1 D r φ z| ≤ 2*H*F ∧ |axc2bL2 D r φ z| ≤ 2*H*F := by
  have halg (a b c d : ℝ) (ha : |a| ≤ H) (hb : |b| ≤ F)
      (hc : |c| ≤ H) (hd : |d| ≤ F) : |-a*b-c*d| ≤ 2*H*F := by
    calc
      _ ≤ |a| *|b|+|c| *|d| := by
        simpa only [abs_mul,abs_neg] using abs_sub (-a*b) (c*d)
      _ ≤ H*F+H*F := by gcongr
      _ = _ := by ring
  exact ⟨halg _ _ _ _ hUU hQ hUV hP,halg _ _ _ _ hVU hQ hVV hP⟩

/-- Graph node BNC09-03, actual second scalar bound: the actual frozen solution obeys the uniform AXC2b bounds
throughout the closed quadrant, including its corner. All transport
identities are derived rather than assumed. -/
theorem bnc0903_actual_second_bound {Λ c η m M B L : ℝ} (hη : 0 < η)
    {Ω2 r φ : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hX : IsDoubleNullSolution 2 Λ (bncQuadrant c η) Ω2 r φ)
    (hm : (1/4:ℝ) ≤ m) (hρ : M/m ≤ 2)
    (hloop : ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num)).comp
        (geometricRow hη g false (show (0:ℝ)<1 by norm_num)
          (show (0:ℝ)≤3 by norm_num))‖ ≤ (1/2:ℝ))
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hEdgeM : ∀ u ∈ Icc (c-η) c,
      |partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) (u,c)| ≤ B)
    (hEdgeQ : ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η) φ) (c,v)| ≤ B)
    (hEdgeP : ∀ u ∈ Icc (c-η) c,
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η) φ) (u,c)| ≤ B)
    (hSource : ∀ z ∈ bncQuadrant c η,
      |axc2bL1 (bncQuadrant c η) r φ z| ≤ L ∧
      |axc2bL2 (bncQuadrant c η) r φ z| ≤ L) :
    ∀ z ∈ bncQuadrant c η,
      |partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) z| ≤ 25*B+200*L ∧
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η) φ) z| ≤ 25*B+200*L ∧
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η) φ) z| ≤ 25*B+200*L := by
  obtain ⟨T,Q1,P1,eM,eQ,eP,L1,L2,hfields,hT,hQ,hP⟩ :=
    bnc0903_actual_second_rows hη g hX
  have heM : ‖eM‖ ≤ B := lp.norm_le_of_forall_le hB (by
    intro p
    change |eM p| ≤ B
    rw [(hfields p).2.2.2.2.2.1]
    exact hEdgeM _ p.property.1.1)
  have heQ : ‖eQ‖ ≤ B := lp.norm_le_of_forall_le hB (by
    intro p
    change |eQ p| ≤ B
    rw [(hfields p).2.2.2.2.2.2.1]
    exact hEdgeQ _ p.property.1.2)
  have heP : ‖eP‖ ≤ B := lp.norm_le_of_forall_le hB (by
    intro p
    change |eP p| ≤ B
    rw [(hfields p).2.2.2.2.2.2.2]
    exact hEdgeP _ p.property.1.1)
  have hL1 : ‖L1‖ ≤ L := lp.norm_le_of_forall_le hL (by
    intro p
    change |L1 p| ≤ L
    rw [(hfields p).2.2.2.1]
    exact (hSource _ p.property.1).1)
  have hL2 : ‖L2‖ ≤ L := lp.norm_le_of_forall_le hL (by
    intro p
    change |L2 p| ≤ L
    rw [(hfields p).2.2.2.2.1]
    exact (hSource _ p.property.1).2)
  obtain ⟨hTb,hQb,hPb⟩ := bnc0903_secondSystem_bound hη g hm hρ hloop
    T Q1 P1 eM eQ eP L1 L2 hB hL heM heQ heP hL1 hL2 hT hQ hP
  intro z hz
  by_cases hc : z=(c,c)
  · subst z
    have h0 : c ∈ Icc (c-η) c := ⟨by linarith,le_rfl⟩
    have h1 : c ∈ Icc c (c+η) := ⟨le_rfl,by linarith⟩
    exact ⟨(hEdgeM _ h0).trans (by nlinarith),(hEdgeQ _ h1).trans (by nlinarith),
      (hEdgeP _ h0).trans (by nlinarith)⟩
  · let p : bncPuncturedQuadrant c η := ⟨z,hz,hc⟩
    have hTpt := lp.norm_apply_le_norm ENNReal.top_ne_zero T p
    have hQpt := lp.norm_apply_le_norm ENNReal.top_ne_zero Q1 p
    have hPpt := lp.norm_apply_le_norm ENNReal.top_ne_zero P1 p
    rw [(hfields p).1] at hTpt
    rw [(hfields p).2.1] at hQpt
    rw [(hfields p).2.2.1] at hPpt
    exact ⟨hTpt.trans (hTb.trans (by nlinarith)),hQpt.trans hQb,hPpt.trans hPb⟩

end CriticalCollapse.B03265
