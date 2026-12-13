module

public import CriticalCollapse.Proofs.P66ExtA.BootstrapFunctionals
public import CriticalCollapse.Proofs.P66ExtA.ExteriorData
public import CriticalCollapse.Proofs.Boot271.Root

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §2.10, E/A): close the actual eight k=2 functionals on
the entire natural rectangle, starting with bare constrained edge data.
This is the existence/continuation reduction. The named hypotheses are
local analytic projections of P52P, P52P-N and the transported endpoint
rows; none assumes a solution on the full rectangle or bootstrap closure.
The pointwise P1–P5/threshold instance remains a separate obligation. -/
theorem exteriorBootstrap_fullWidth_of_inputs {a b W Λ CH β δ₁ δ₂ : ℝ}
    (hb : b < 0) (hΛ : Λ < 0) (hCH : 0 < CH)
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hData : RectangleData 2 a b 0 W XB XL) :
    let K := kR a b 0 W
    let Dev := BackwardDevelopment 2 Λ K (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2)
    ∀ (_hP52PN : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ j, ContinuousOn (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j) d.domain)
      (_hP52P : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
        (∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1) →
        ∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1/2)
      (_hP52PPreliminary : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
        (∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1) →
        ∀ p ∈ G, (2*CH)⁻¹*|b| ≤ d.radius p ∧ d.lapse p ≤ 2*CH)
      (_hCornerJets : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        (∀ i ≤ 1, |((partialV d.domain)^[i+2] d.radius) (b,0)| ≤
          |b|^(((i : ℝ)+1)*β+1+δ₁)/2) ∧
        (∀ i ≤ 1, |((partialV d.domain)^[i+1] (fun p => Real.log (d.lapse p))) (b,0)| ≤
          |b|^((i : ℝ)*β+δ₂)/2)),
    ∃ d : Dev, IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
      IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
      (∀ p ∈ K, 0 < d.radius p) ∧
      (∀ j, ∀ p ∈ K, exteriorBootstrapQ K d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1/2) := by
  dsimp only
  intro hP52PN hP52P hPreliminary hCornerJets
  obtain ⟨d,hmax,_,hBoot⟩ := Boot271.gtContBoot_rectangle_of_data hData hΛ
  let K := kR a b 0 W
  let q := exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b
  have hKClosed : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hCl : closure (K \ ∅) = K := by rw [sdiff_empty,hKClosed.closure_eq]
  have hEmpty : IsBPast K ∅ := ⟨empty_subset _,by intro p hp; exact hp.elim⟩
  have hKPast : IsBPast K K := ⟨Subset.rfl,by intro p hp z hz _; exact hz⟩
  have hr₁ : 0 < (2*CH)⁻¹*|b| := mul_pos (inv_pos.mpr (by positivity)) (abs_pos.mpr hb.ne)
  have hCorner := exteriorBootstrap_corner (φ := d.scalar) hb (hCornerJets d hmax).1 (hCornerJets d hmax).2
  have hBS1 : ∀ j, ∀ p ∈ d.domain ∩ closure (K \ ∅),
      tauR b 0 p = 0 ∨ p ∈ (∅ : Set (ℝ × ℝ)) → q j p ≤ 1 := by
    intro j p hp hTau
    rcases hTau with ht | he
    · have hpk : p ∈ K := d.sub hp.1
      have heq : p = (b,0) := by
        unfold tauR at ht
        apply Prod.ext <;> dsimp only [Prod.fst,Prod.snd] <;> dsimp only [K,kR,mem_prod,mem_Icc] at hpk
        all_goals linarith [hpk.1.2,hpk.2.1]
      subst p
      exact (hCorner j).trans (by norm_num)
    · exact he.elim
  obtain ⟨hKD,hImproved⟩ := hBoot ∅ K 8 q 1 ((2*CH)⁻¹*|b|) 0 (2*CH)
    isCompact_empty hEmpty (isCompact_kR a b 0 W) hKPast (empty_subset _) (empty_subset _)
    zero_lt_one hr₁ (fun j => (hP52PN d hmax j).mono inter_subset_left)
    (by intro p hp; exact hp.elim) hBS1
    (by
      intro G hGc hG _ hGD hq
      have hGCl : ∀ p ∈ G, p ∈ closure (K \ ∅) := by
        intro p hp
        rw [hCl]
        exact d.sub (hGD hp).1
      intro j p hp
      exact hP52P d hmax G hGc hG (fun p hp => (hGD hp).1)
        (fun j p hp => hq j p ⟨hp,hGCl p hp⟩) j p hp.1)
    (by
      intro G hGc hG _ hGD hq
      have hGCl : ∀ p ∈ G, p ∈ closure (K \ ∅) := by
        intro p hp
        rw [hCl]
        exact d.sub (hGD hp).1
      intro p hp
      exact hPreliminary d hmax G hGc hG (fun p hp => (hGD hp).1)
        (fun j p hp => hq j p ⟨hp,hGCl p hp⟩) p hp.1)
  have hEq : d.domain = K := Subset.antisymm d.sub hKD
  refine ⟨d,hmax,hEq,?_,?_,?_⟩
  · change IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar
    rw [← hEq]
    exact d.solution
  · intro p hp
    exact d.positive p (hKD hp) (by simp)
  · intro j p hp
    have hpc : p ∈ closure (K \ ∅) := by rw [hCl]; exact hp
    have hi := hImproved j p hpc
    change exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1/2 at hi
    simpa only [hEq] using hi

end CriticalCollapse.P66ExtA
