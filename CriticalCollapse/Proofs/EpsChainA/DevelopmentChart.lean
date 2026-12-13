module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentCone
public import CriticalCollapse.Proofs.Rs264.Gauge

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set CentreExt DoubleNull

/-- Definition 6.1 (L2303–2330, VP-15): an actual frozen development
pulls back to the original characteristic coordinates on every compact cone
segment. The source area chart supplies the radius and scalar prescriptions;
unit incoming slope identifies the actual incoming derivatives. Domain
geometry, the C2 solution and the vertex lapse/radius/mass are consequences,
not additional assumptions about the future development. -/
theorem development_sourceChart
    {Λ R a b : ℝ} {psi F Fi : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (h : IsDevelopment 2 Λ R psi D O r phi)
    (hab : a < b) (hF : IsIncrDiffeoOn 3 F Fi (Icc a b) (F '' Icc a b))
    (hF0 : F a = 0) (hF1 : derivWithin F (Icc a b) a = 1) (hReach : F b ≤ 2*R) :
    let DS := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ (F p.1,F p.2) ∈ D}
    let OS := fun p : ℝ × ℝ => O (F p.1,F p.2)*
      (derivWithin F (Icc a b) p.1*derivWithin F (Icc a b) p.2)
    let rS := fun p : ℝ × ℝ => r (F p.1,F p.2)
    let phiS := fun p : ℝ × ℝ => phi (F p.1,F p.2)
    IsDoubleNullSolution 2 Λ DS OS rS phiS ∧
    (∃ W : Set (ℝ × ℝ), IsOpen W ∧ DS = W ∩ centreTriangle a b) ∧
    (∀ v ∈ Icc a b, (a,v) ∈ DS ∧ rS (a,v) = F v/2 ∧
      phiS (a,v) = psi (F v/2) ∧
      partialU DS rS (a,v) = partialU D r (0,F v)) ∧
    OS (a,a) = 1 ∧ rS (a,a) = 0 ∧ hawkingMass Λ DS OS rS (a,a) = 0 := by
  intro DS OS rS phiS
  let H := fun p : ℝ × ℝ => (F p.1,F p.2)
  let T := centreTriangle a b
  let TM := centreTriangle 0 (F b)
  let DM := D ∩ TM
  have hFa : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hFb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hFb0 : 0 < F b := by simpa only [hF0] using hF.strictMonoOn hFa hFb hab
  have hBox : T ⊆ Icc a b ×ˢ Icc a b := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hImage : H '' T = TM := Rs264.gtCtRs_chartTriangle hF hab le_rfl hF0
  have hMap : MapsTo H T TM := by rw [← hImage]; exact mapsTo_image H T
  have hToDoD : TM ⊆ domainOfDependence R := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.trans hReach⟩
  obtain ⟨U,hU,hDU⟩ := h.2.2.1
  have hH : ContinuousOn H T :=
    (hF.contDiffOn.continuousOn.comp continuous_fst.continuousOn
      (fun p hp => (hBox hp).1)).prodMk
    (hF.contDiffOn.continuousOn.comp continuous_snd.continuousOn
      (fun p hp => (hBox hp).2))
  obtain ⟨W,hW,hWU⟩ := continuousOn_iff'.mp hH U hU
  have hDS : DS = W ∩ T := by
    rw [← hWU]
    ext p
    constructor
    · rintro ⟨hpa,hpu,hpb,hpD⟩
      exact ⟨(hDU ▸ hpD).1,⟨hpa,hpu,hpb⟩⟩
    · rintro ⟨hpU,hpT⟩
      exact ⟨hpT.1,hpT.2.1,hpT.2.2,hDU ▸ ⟨hpU,hToDoD (hMap hpT)⟩⟩
  have hUnique : UniqueDiffOn ℝ DS := by
    rw [hDS,inter_comm]
    exact (uniqueDiffOn_centreTriangle hab).inter hW
  have hSub : DS ⊆ T := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hR : IsNullReparam 3 F Fi F Fi (Icc a b) (F '' Icc a b)
      (Icc a b) (F '' Icc a b) DS DM := by
    refine ⟨hF,hF,fun p hp => hBox (hSub hp),?_⟩
    ext p
    constructor
    · rintro ⟨hpD,hpT⟩
      obtain ⟨q,hq,rfl⟩ := hImage ▸ hpT
      exact ⟨q,⟨hq.1,hq.2.1,hq.2.2,hpD⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.2.2.2,hMap (hSub hq)⟩
  have hs := h.2.2.2.2.2.1
  have hUniqueM : UniqueDiffOn ℝ DM := hR.uniqueDiffOn_image (by norm_num) hUnique
  have hsM := Model2.isDoubleNullSolution_mono hs (inter_subset_left : DM ⊆ D) hUniqueM
  have hOlaw : ∀ p ∈ DS, O (F p.1,F p.2) = OS p /
      (derivWithin F (Icc a b) p.1*derivWithin F (Icc a b) p.2) := by
    intro p hp
    exact (mul_div_cancel_right₀ _ (mul_ne_zero
      (hF.derivWithin_pos (by norm_num) (hBox (hSub hp)).1).ne'
      (hF.derivWithin_pos (by norm_num) (hBox (hSub hp)).2).ne')).symm
  have hsS := (isDoubleNullSolution_reparam_iff hR
    (fun _ _ => rfl) (fun _ _ => rfl) hOlaw).mp hsM
  have hCone : ∀ v ∈ Icc a b, (a,v) ∈ DS := by
    intro v hv
    have hlo : 0 ≤ F v := by simpa only [hF0] using hF.strictMonoOn.monotoneOn hFa hv hv.1
    have hhi : F v ≤ 2*R := (hF.strictMonoOn.monotoneOn hv hFb hv.2).trans hReach
    exact ⟨le_rfl,hv.1,hv.2,by simpa only [hF0] using h.2.2.2.2.1 ⟨rfl,hlo,hhi⟩⟩
  have hDeriv : ∀ v ∈ Icc a b,
      partialU DS rS (a,v) = partialU D r (0,F v) := by
    intro v hv
    have hp := hCone v hv
    have he := (partials_r_of_reparam hR (by norm_num) hUnique
      (hsS.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp).1
    have hi := hF.derivWithin_inv_mul (by norm_num) hFa
    rw [hF1,mul_one] at hi
    rw [hi,one_mul,hF0] at he
    have hrest := Model2.partialU_subset (inter_subset_left : DM ⊆ D) hUniqueM
      (hR.mem_image hp).1 (hs.2.2.2.1.differentiableOn (by norm_num) _
        (hR.mem_image hp).1.1)
    rw [hF0] at hrest
    exact he.symm.trans hrest
  have hVertex := development_vertex_normalization h
  have hOS : OS (a,a) = 1 := by dsimp only [OS]; rw [hF0,hF1,hVertex.1]; norm_num
  have hrS : rS (a,a) = 0 := by dsimp only [rS]; rw [hF0,hVertex.2.1]
  refine ⟨hsS,⟨W,hW,hDS⟩,?_,hOS,hrS,?_⟩
  · intro v hv
    have hp := hCone v hv
    have hp' : (0,F v) ∈ initialCone R := ⟨rfl,
      by simpa only [hF0] using hF.strictMonoOn.monotoneOn hFa hv hv.1,
      (hF.strictMonoOn.monotoneOn hv hFb hv.2).trans hReach⟩
    have hd := h.2.2.2.2.2.2.2.2 _ hp'
    exact ⟨hp,by simpa only [rS,hF0] using hd.1,
      by simpa only [phiS,hF0] using hd.2,hDeriv v hv⟩
  · have hp := hCone a hFa
    have hm := (hawkingMass_sign_reparam hR (fun _ _ => rfl)
      (fun _ _ => rfl) hOlaw hsS hp).1
    have hpM := hR.mem_image hp
    have hv := Model2.partialV_subset (inter_subset_left : DM ⊆ D) hUniqueM
      hpM.1 (hs.2.2.2.1.differentiableOn (by norm_num) _ hpM.1.1)
    have hu := Model2.partialU_subset (inter_subset_left : DM ⊆ D) hUniqueM
      hpM.1 (hs.2.2.2.1.differentiableOn (by norm_num) _ hpM.1.1)
    rw [hF0] at hm hv hu
    have hmD : hawkingMass Λ DM O r (0,0) = hawkingMass Λ D O r (0,0) := by
      simp only [hawkingMass,DM,hv,hu]
    exact hm.symm.trans (hmD.trans hVertex.2.2.1)

end CriticalCollapse.EpsChainA
