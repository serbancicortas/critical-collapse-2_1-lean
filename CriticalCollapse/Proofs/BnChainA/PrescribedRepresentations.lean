module

public import CriticalCollapse.Proofs.BnChainA.PrescribedOldChart
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.BnChainA.ContinuationExport

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 BnChainB DoubleNull Geom

/-- Once BNASM-B2 has attained the whole mixed polygon, the old-V
representation and the fixed BNC-01 representation are the same
solution's pullbacks. This supplies the fixed-epsilon regularity and
radius positivity across both interfaces (BNC-D-BOUNDS L.292–331). -/
theorem bndO1_prescribed_representations {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t b vStar V₀ : ℝ} (hu : uIn < t) (htb : t < b) (hb : b < 0)
    (htS : t ≤ vStar) (hS : vStar < 0) (hV₀ : 0 < V₀)
    {K Ki : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hEq : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VGamma n b)))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (kM uIn t (K V₀)) Ω r φ)
    (hSlope : ∀ p ∈ kM uIn t (K V₀), 0 < partialV (kM uIn t (K V₀)) r p) :
    let A := b0VGamma n uIn
    let J := Icc A V₀
    let I := Icc uIn t
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H J
    let JH := Icc uIn (H V₀)
    let D := bndRetainedOldV n uIn t V₀
    let Q := kM uIn t (K V₀)
    let QH := kM uIn t (H V₀)
    ∃ G : ℝ → ℝ, EqOn G K (Icc (b0VGamma n t) V₀) ∧
    (∀ u ∈ I, G (b0VGamma n u) = u) ∧
    IsNullReparam 4 id id G (Function.invFunOn G J) I I J (Icc uIn (K V₀)) D Q ∧
    IsNullReparam 4 id id (G ∘ F) (H ∘ Function.invFunOn G J) I I JH (Icc uIn (K V₀)) QH Q ∧
    IsDoubleNullSolution 3 Λ D (paperChartLapse J G Ω) (paperChartField G r) (paperChartField G φ) ∧
    IsDoubleNullSolution 3 Λ QH (paperChartLapse JH (G ∘ F) Ω)
      (paperChartField (G ∘ F) r) (paperChartField (G ∘ F) φ) ∧
    (∀ p ∈ D, 0 < partialV D (paperChartField G r) p) ∧
    (∀ p ∈ QH, 0 < partialV QH (paperChartField (G ∘ F) r) p) ∧
    (∀ p ∈ D, hawkingMass Λ D (paperChartLapse J G Ω) (paperChartField G r) p =
      hawkingMass Λ Q Ω r (p.1,G p.2)) := by
  intro A J I H F JH D Q QH
  obtain ⟨G,hGK,hCentre,hG,hDom,hChart⟩ := bndO1_extended_prescribed_chart hn hu htb hb hV₀ hK hEq
  obtain ⟨hDomH,hChartH⟩ := bndO1_source_chart hn hu htS hS hV₀.le
  change paperChartDomain I J G Q = D at hDom
  change paperChartDomain I J H QH = D at hDomH
  change IsNullReparam 4 id id H F I I J JH D QH at hChartH
  let χ := G ∘ F
  have hχ : IsIncrDiffeoOn 4 χ (H ∘ Function.invFunOn G J) JH (Icc uIn (K V₀)) :=
    bnc01_diffeomorphism_comp hChartH.hg.symm hG
  have hInto : Q ⊆ I ×ˢ Icc uIn (K V₀) :=
    fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hDomχ : paperChartDomain I JH χ Q = QH := by
    ext p
    constructor
    · intro hp
      have hq : (p.1,F p.2) ∈ D := by
        rw [← hDom]
        exact ⟨⟨hp.1.1,hChartH.hg.mapsTo_inv hp.1.2⟩,hp.2⟩
      have h := (hChartH.mem_image hq).1
      change (p.1,H (F p.2)) ∈ QH at h
      rwa [hChartH.hg.rightInvOn hp.1.2] at h
    · intro hp
      have hp' : p ∈ I ×ˢ JH := ⟨⟨hp.1,hp.2.1⟩,hp.1.trans hp.2.2.1,hp.2.2.2⟩
      have hq : (p.1,F p.2) ∈ D := by
        rw [← hDomH]
        refine ⟨⟨hp'.1,hChartH.hg.mapsTo_inv hp'.2⟩,?_⟩
        change (p.1,H (F p.2)) ∈ QH
        rwa [hChartH.hg.rightInvOn hp'.2]
      rw [← hDom] at hq
      exact ⟨hp',hq.2⟩
  have hRχ := bn05_chart_from_diffeo ordConnected_Icc
    (show I.Nontrivial from ⟨uIn,⟨le_rfl,hu.le⟩,t,⟨hu.le,le_rfl⟩,hu.ne⟩) hχ hInto
  have hChartPull : IsNullReparam 4 id id G (Function.invFunOn G J) I I J (Icc uIn (K V₀))
      (paperChartDomain I J G Q) Q := by rwa [hDom]
  have hsOld := bn05_paper_representation hChartPull hs
  rw [hDom] at hsOld
  have hsFix := bn05_paper_representation hRχ hs
  rw [hDomχ] at hRχ hsFix
  have positive {J' S : Set ℝ} {D' : Set (ℝ × ℝ)} {f fi : ℝ → ℝ}
      (hR : IsNullReparam 4 id id f fi I I J' S D' Q)
      (hSol : IsDoubleNullSolution 3 Λ D' (paperChartLapse J' f Ω)
        (paperChartField f r) (paperChartField f φ))
      (p : ℝ × ℝ) (hp : p ∈ D') : 0 < partialV D' (paperChartField f r) p := by
    have hP := partials_r_of_reparam (k := 3) hR (by norm_num) hSol.2.1
      (hSol.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp
    have hq := (hR.mem_image hp).1
    have hz := (hR.mem hq).2.2.2
    have hLower := hSlope _ hq
    rw [hP.2] at hLower
    exact pos_of_mul_pos_right hLower (hR.hg.symm.derivWithin_pos (by norm_num) hz).le
  refine ⟨G,hGK,hCentre,hChart,hRχ,hsOld,hsFix,positive hChart hsOld,positive hRχ hsFix,?_⟩
  intro p hp
  have hΩ (q : ℝ × ℝ) (hq : q ∈ D) : Ω (id q.1,G q.2) =
      paperChartLapse J G Ω q/(derivWithin id I q.1*derivWithin G J q.2) := by
    have hi := (hasDerivWithinAt_id q.1 I).derivWithin (uniqueDiffOn_Icc hu q.1 (hChart.sub hq).1)
    have hg := (hChart.hg.derivWithin_pos (by norm_num) (hChart.sub hq).2).ne'
    change Ω (q.1,G q.2) = Ω (q.1,G q.2)*derivWithin G J q.2 /
      (derivWithin id I q.1*derivWithin G J q.2)
    rw [hi,one_mul,mul_div_cancel_right₀ _ hg]
  exact (hawkingMass_sign_reparam hChart (fun _ _ => rfl) (fun _ _ => rfl) hΩ hsOld hp).1.symm

end CriticalCollapse.BnChainA
