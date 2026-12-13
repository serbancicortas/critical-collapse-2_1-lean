module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section

namespace CriticalCollapse.Remainder
open Set Geom LocRi191 DoubleNull

variable {k : ℕ} {Λ a a' b X X' : ℝ}
  {f : ℝ → ℝ} {Ωd rd φd Ωd' rd' φd' : ℝ × ℝ → ℝ}

/-- Definition 6.2 and GT-CONT-U. Restrict a
mixed development to a later lower cone cutoff and a smaller outgoing
range in the same chart. The centre normalization remains valid for
the restricted within-domain derivatives. -/
def mixedDevelopment_restrictCutoffs
    (d : BackwardDevelopment k Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd)
    (ha : a ≤ a') (hab : a' < b) (hbX : b < X') (hX : X' ≤ X) :
    BackwardDevelopment k Λ (kM a' b X') (dataM a' b X') centerLine f Ωd rd φd := by
  let K := kM a' b X'
  have hK : K ⊆ kM a b X := fun p hp =>
    ⟨ha.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hX⟩
  have hA : dataM a' b X' ⊆ dataM a b X := by
    intro p hp
    rcases hp with hc | ho
    · exact Or.inl ⟨hc.1, ha.trans hc.2.1, hc.2.2⟩
    · exact Or.inr ⟨ho.1, ho.2.1, ho.2.2.trans hX⟩
  have hAK : dataM a' b X' ⊆ K := by
    intro p hp
    rcases hp with hc | ho
    · exact ⟨hc.2.1, hc.2.2, hc.1.le, hc.1 ▸ hc.2.2.trans hbX.le⟩
    · exact ⟨ho.1.symm ▸ hab.le, ho.1.le, ho.1.symm ▸ ho.2.1, ho.2.2⟩
  have hopen : ∃ O, IsOpen O ∧ d.domain ∩ K = O ∩ K := by
    obtain ⟨O,hO,hD⟩ := d.relativeOpen
    refine ⟨O,hO,?_⟩
    rw [hD]
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp => ⟨⟨hp.1,hK hp.2⟩,hp.2⟩⟩
  have hUnique : UniqueDiffOn ℝ (d.domain ∩ K) := by
    obtain ⟨O,hO,hD⟩ := hopen
    rw [hD,inter_comm]
    exact (gtContU_uniqueDiff_kM hab hbX).inter hO
  refine {
    domain := d.domain ∩ K
    lapse := d.lapse
    radius := d.radius
    scalar := d.scalar
    sub := inter_subset_right
    relativeOpen := hopen
    past := ⟨inter_subset_right, fun p hp q hq hle =>
      ⟨d.past.2 p hp.1 q (hK hq) hle,hq⟩⟩
    contains := fun p hp => ⟨d.contains (hA hp),hAK hp⟩
    solution := Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUnique
    data := ⟨d.data.1.mono hA,d.data.2.1.mono hA,d.data.2.2.mono hA⟩
    positive := fun p hp => d.positive p hp.1
    centre := ?_ }
  intro p hp
  obtain ⟨hr,hv,hΩ,hφ⟩ := d.centre p ⟨hp.1.1,hp.2⟩
  have hder := Model2.partialV_subset inter_subset_left hUnique hp.1
    (d.solution.2.2.2.1.differentiableOn (by norm_num) p hp.1.1)
  exact ⟨hr,hder.trans hv,hΩ,hφ⟩

/-- Definition 6.2 and GT-CONT-U. Two mixed
developments in the same normalized gauge with different ambient
cutoffs agree wherever both reach, provided their complete prescribed
outgoing traces agree up to the smaller upper cutoff. The centre part
of the common data agrees by the shared normalization. -/
theorem mixedDevelopment_agreement_on_common_cutoffs
    (hΛ : Λ < 0) (ha : max a a' < b) (hX : b < min X X')
    (d : BackwardDevelopment k Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd)
    (e : BackwardDevelopment k Λ (kM a' b X') (dataM a' b X') centerLine f Ωd' rd' φd')
    (hOut : ∀ v ∈ Icc b (min X X'),
      d.lapse (b,v) = e.lapse (b,v) ∧ d.radius (b,v) = e.radius (b,v) ∧
        d.scalar (b,v) = e.scalar (b,v)) :
    EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
      EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
      EqOn d.scalar e.scalar (d.domain ∩ e.domain) := by
  let D := mixedDevelopment_restrictCutoffs d (le_max_left a a') ha hX (min_le_left X X')
  let E := mixedDevelopment_restrictCutoffs e (le_max_right a a') ha hX (min_le_right X X')
  have hData (p : ℝ × ℝ) (hp : p ∈ dataM (max a a') b (min X X')) :
      e.lapse p = Ωd p ∧ e.radius p = rd p ∧ e.scalar p = φd p := by
    have hd := D.contains hp
    have he := E.contains hp
    have hSame : d.lapse p = e.lapse p ∧ d.radius p = e.radius p ∧ d.scalar p = e.scalar p := by
      rcases hp with hc | ho
      · have hcD := D.centre p ⟨hd,hc.1⟩
        have hcE := E.centre p ⟨he,hc.1⟩
        exact ⟨hcD.2.2.1.trans hcE.2.2.1.symm,hcD.1.trans hcE.1.symm,
          hcD.2.2.2.trans hcE.2.2.2.symm⟩
      · rcases p with ⟨u,v⟩
        change u = b ∧ v ∈ Icc b (min X X') at ho
        obtain ⟨rfl,hv⟩ := ho
        exact hOut _ hv
    exact ⟨hSame.1.symm.trans (D.data.1 hp),hSame.2.1.symm.trans (D.data.2.1 hp),
      hSame.2.2.symm.trans (D.data.2.2 hp)⟩
  let E' : BackwardDevelopment k Λ (kM (max a a') b (min X X'))
      (dataM (max a a') b (min X X')) centerLine f Ωd rd φd :=
    { E with data := ⟨fun _ hp => (hData _ hp).1,fun _ hp => (hData _ hp).2.1,
        fun _ hp => (hData _ hp).2.2⟩ }
  have hOverlap := gtContU_mixed_overlap hΛ D E'
  have hSub : d.domain ∩ e.domain ⊆ D.domain ∩ E'.domain := by
    intro p hp
    have hd := d.sub hp.1
    have he := e.sub hp.2
    have hK : p ∈ kM (max a a') b (min X X') :=
      ⟨max_le hd.1 he.1,hd.2.1,hd.2.2.1,le_min hd.2.2.2 he.2.2.2⟩
    exact ⟨⟨hp.1,hK⟩,⟨hp.2,hK⟩⟩
  exact ⟨hOverlap.1.mono hSub,hOverlap.2.1.mono hSub,hOverlap.2.2.mono hSub⟩

/-- Definition 6.2, GT-CONT-U and GT-32. Pull the mixed development back
along an increasing outgoing gauge that fixes the centre interval.
Prescribed field values transform with the same lapse Jacobian as the
solution fields. -/
noncomputable def mixedDevelopment_pullbackGauge {g gi : ℝ → ℝ}
    (hab : a < b) (hbX : b < X')
    (hg : IsIncrDiffeoOn (k+1) g gi (Icc a X') (Icc a X))
    (hFix : EqOn g id (Icc a b))
    (d : BackwardDevelopment k Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let J := fun p : ℝ × ℝ => derivWithin g (Icc a X') p.2
    BackwardDevelopment k Λ (kM a b X') (dataM a b X') centerLine f
      (fun p => Ωd (F p)*J p) (rd ∘ F) (φd ∘ F) := by
  intro F J
  let K := kM a b X'
  let D := F ⁻¹' d.domain ∩ K
  let Ω := fun p => d.lapse (F p)*J p
  let r := d.radius ∘ F
  let φ := d.scalar ∘ F
  have hsub : K ⊆ Icc a b ×ˢ Icc a X' := fun p hp =>
    ⟨⟨hp.1,hp.2.1⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩
  have hMaps : MapsTo F K (kM a b X) := by
    intro p hp
    obtain ⟨hu,hv⟩ := hsub hp
    have hgu : g p.1 = p.1 := hFix hu
    exact ⟨hu.1,hu.2,hgu ▸ hg.strictMonoOn.monotoneOn
      (Icc_subset_Icc_right hbX.le hu) hv hp.2.2.1,(hg.mapsTo hv).2⟩
  have hData : MapsTo F (dataM a b X') (dataM a b X) := by
    intro p hp
    rcases hp with hc | ho
    · have he : g p.2 = p.1 := hc.1 ▸ hFix ⟨hc.2.1,hc.2.2⟩
      exact Or.inl ⟨he.symm,hc.2.1,hc.2.2⟩
    · have hv : p.2 ∈ Icc a X' := ⟨hab.le.trans ho.2.1,ho.2.2⟩
      have hgb : g b = b := hFix ⟨hab.le,le_rfl⟩
      exact Or.inr ⟨ho.1,⟨hgb ▸ hg.strictMonoOn.monotoneOn
        ⟨hab.le,hbX.le⟩ hv ho.2.1,(hg.mapsTo hv).2⟩⟩
  have hDataK : dataM a b X' ⊆ K := by
    intro p hp
    rcases hp with hc | ho
    · exact ⟨hc.2.1,hc.2.2,hc.1.le,hc.1 ▸ hc.2.2.trans hbX.le⟩
    · exact ⟨ho.1.symm ▸ hab.le,ho.1.le,ho.1.symm ▸ ho.2.1,ho.2.2⟩
  have hImage : d.domain = F '' D := by
    ext p
    constructor
    · intro hp
      have hK := d.sub hp
      have hv : p.2 ∈ Icc a X := ⟨hK.1.trans hK.2.2.1,hK.2.2.2⟩
      have hi := hg.mapsTo_inv hv
      have hF : F (p.1,gi p.2) = p := Prod.ext rfl (hg.rightInvOn hv)
      have hu : p.1 ∈ Icc a X' := ⟨hK.1,hK.2.1.trans hbX.le⟩
      have hle : p.1 ≤ gi p.2 := by
        have hgu : g p.1 = p.1 := hFix ⟨hK.1,hK.2.1⟩
        exact hg.strictMonoOn.le_iff_le hu hi |>.mp
          (by rw [hgu,hg.rightInvOn hv]; exact hK.2.2.1)
      have hMem : F (p.1,gi p.2) ∈ d.domain := by rw [hF]; exact hp
      exact ⟨(p.1,gi p.2),⟨hMem,⟨hK.1,hK.2.1,hle,hi.2⟩⟩,hF⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
  have hId : IsIncrDiffeoOn (k+1) id id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩
  have hRep : IsNullReparam (k+1) id id g gi univ univ (Icc a X') (Icc a X) D d.domain :=
    ⟨hId,hg,fun p hp => ⟨mem_univ _, (hsub hp.2).2⟩,hImage⟩
  have hSol : IsDoubleNullSolution k Λ D Ω r φ := by
    refine (isDoubleNullSolution_reparam_iff hRep (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp d.solution
    intro p hp
    have hpos := hg.derivWithin_pos (by omega) (hsub hp.2).2
    simp [Ω,F,J,derivWithin_univ,hpos.ne']
  have hOpen : ∃ O, IsOpen O ∧ D = O ∩ K := by
    obtain ⟨O,hO,hD⟩ := d.relativeOpen
    have hF : ContinuousOn F K := continuous_fst.continuousOn.prodMk
      (hg.contDiffOn.continuousOn.comp continuous_snd.continuousOn (fun p hp => (hsub hp).2))
    obtain ⟨U,hU,hUeq⟩ := continuousOn_iff'.mp hF O hO
    refine ⟨U,hU,?_⟩
    rw [← hUeq]
    ext p
    change (F p ∈ d.domain ∧ p ∈ K) ↔ (F p ∈ O ∧ p ∈ K)
    rw [hD]
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hMaps hp.2⟩,hp.2⟩⟩
  have hCenterEq (p : ℝ × ℝ) (hp : p ∈ K) (hc : p ∈ centerLine) : F p = p := by
    have huv : p.1 = p.2 := hc
    have he : g p.2 = p.2 := hFix (huv ▸ (hsub hp).1)
    exact Prod.ext rfl he
  refine {
    domain := D
    lapse := Ω
    radius := r
    scalar := φ
    sub := inter_subset_right
    relativeOpen := hOpen
    past := ⟨inter_subset_right,?_⟩
    contains := fun p hp => ⟨d.contains (hData hp),hDataK hp⟩
    solution := hSol
    data := ⟨fun p hp => congrArg (· * J p) (d.data.1 (hData hp)),
      fun _ hp => d.data.2.1 (hData hp),fun _ hp => d.data.2.2 (hData hp)⟩
    positive := ?_
    centre := ?_ }
  · intro p hp q hq hqp
    exact ⟨d.past.2 (F p) hp.1 (F q) (hMaps hq)
      ⟨hqp.1,hg.strictMonoOn.monotoneOn (hsub hq).2 (hsub hp.2).2 hqp.2⟩,hq⟩
  · intro p hp hOff
    apply d.positive (F p) hp.1
    intro hc
    have huv : p.1 = g p.2 := hc
    have hgu : g p.1 = p.1 := hFix (hsub hp.2).1
    exact hOff (hg.strictMonoOn.injOn (Icc_subset_Icc_right hbX.le (hsub hp.2).1)
      (hsub hp.2).2 (hgu.trans huv))
  · intro p hp
    have huv : p.1 = p.2 := hp.2
    have hFixP := hCenterEq p hp.1.2 hp.2
    have hu : p.2 ∈ Icc a b := huv ▸ (hsub hp.1.2).1
    have hJ : J p = 1 := by
      have hm : 1 ≤ k+1 := by omega
      have hSmall := ((hg.hasDerivWithinAt hm (hsub hp.1.2).2).mono
        (Icc_subset_Icc_right hbX.le)).derivWithin (uniqueDiffOn_Icc hab _ hu)
      change derivWithin g (Icc a X') p.2 = 1
      rw [← hSmall,derivWithin_congr hFix (hFix hu)]
      exact (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hab _ hu)
    have hFC : F p ∈ centerLine := by rw [hFixP]; exact hp.2
    have hC := d.centre (F p) ⟨hp.1.1,hFC⟩
    have hr := (partials_of_reparam hRep.symm (show 1 ≤ k from by have := hSol.1; omega)
      hSol.2.1 hp.1).1
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ hp.1.1)
    have hv : partialV D r p = J p * partialV d.domain d.radius (F p) := hr.2.2
    exact ⟨hC.1,by rw [hv,hJ,one_mul,hC.2.1],
      by dsimp only [Ω]; rw [hJ,mul_one,hC.2.2.1],hC.2.2.2⟩

/-- Definition 6.2 and Proposition 6.5 (L.2747–2758). Compare two mixed
developments in the same outgoing gauge after a change of coordinates
and cutoffs. Their prescribed radius and scalar data identify the
lapse trace by Raychaudhuri and the centre normalization. -/
theorem mixedDevelopment_agreement_after_gauge_change
    {Y : ℝ} {g gi : ℝ → ℝ} (hΛ : Λ < 0)
    (ha : max a a' < b) (hX : b < min X Y)
    (hg : IsIncrDiffeoOn 4 g gi (Icc a' Y) (Icc a' X'))
    (hFix : EqOn g id (Icc a' b))
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd)
    (e : BackwardDevelopment 3 Λ (kM a' b X') (dataM a' b X') centerLine f Ωd' rd' φd')
    (hOut : ∀ v ∈ Icc b (min X Y), rd (b,v) = rd' (b,g v) ∧ φd (b,v) = φd' (b,g v))
    (hSlope : ∀ v ∈ Icc b (min X Y), 0 < partialV d.domain d.radius (b,v)) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let S := d.domain ∩ (F ⁻¹' e.domain ∩ kM a' b Y)
    EqOn d.lapse (fun p => e.lapse (F p)*derivWithin g (Icc a' Y) p.2) S ∧
      EqOn d.radius (e.radius ∘ F) S ∧ EqOn d.scalar (e.scalar ∘ F) S := by
  let E := mixedDevelopment_pullbackGauge
    ((le_max_right a a').trans_lt ha) (hX.trans_le (min_le_right X Y)) hg hFix e
  have hd (v : ℝ) (hv : v ∈ Icc b (min X Y)) : (b,v) ∈ dataM a b X :=
    Or.inr ⟨rfl,hv.1,hv.2.trans (min_le_left X Y)⟩
  have he (v : ℝ) (hv : v ∈ Icc b (min X Y)) : (b,v) ∈ dataM a' b Y :=
    Or.inr ⟨rfl,hv.1,hv.2.trans (min_le_right X Y)⟩
  have hRF (v : ℝ) (hv : v ∈ Icc b (min X Y)) :
      d.radius (b,v) = E.radius (b,v) ∧ d.scalar (b,v) = E.scalar (b,v) :=
    ⟨(d.data.2.1 (hd v hv)).trans ((hOut v hv).1.trans (E.data.2.1 (he v hv)).symm),
     (d.data.2.2 (hd v hv)).trans ((hOut v hv).2.trans (E.data.2.2 (he v hv)).symm)⟩
  have hb : b ∈ Icc b (min X Y) := ⟨le_rfl,hX.le⟩
  have hVertex : E.lapse (b,b) = d.lapse (b,b) :=
    (E.centre (b,b) ⟨E.contains (he b hb),rfl⟩).2.2.1.trans
      (d.centre (b,b) ⟨d.contains (hd b hb),rfl⟩).2.2.1.symm
  have hLapse := RrChainD.strip2G_outgoingLapse_unique hX E.solution d.solution
    (fun v hv => E.contains (he v hv)) (fun v hv => d.contains (hd v hv))
    (fun v hv => (hRF v hv).1.symm) (fun v hv => (hRF v hv).2.symm) hSlope hVertex
  exact mixedDevelopment_agreement_on_common_cutoffs hΛ ha hX d E
    (fun v hv => ⟨(hLapse v hv).symm,hRF v hv⟩)

/-- Definition 6.2 and Proposition 6.5 (L.2747–2758). Compare the two
mixed witnesses in the physical outgoing labels. A common initial
chart segment through the centre supplies the centre-fixing gauge
transition. Equality of the prescribed physical radius and scalar
traces then identifies the fields on the common part of the strip. -/
theorem mixedDevelopment_agreement_in_physical_labels
    {l s V₀ Y : ℝ} {H Hi K Ki : ℝ → ℝ} (hΛ : Λ < 0)
    (ha : max a a' < b) (hX : b < min X Y) (hls : l ≤ s) (hsV : s ≤ V₀)
    (hH : IsIncrDiffeoOn 4 H Hi (Icc l V₀) (Icc a' Y))
    (hK : IsIncrDiffeoOn 4 K Ki (Icc l V₀) (Icc a' X'))
    (hHs : H s = b) (hPrefix : EqOn H K (Icc l s))
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd)
    (e : BackwardDevelopment 3 Λ (kM a' b X') (dataM a' b X') centerLine f Ωd' rd' φd')
    (hData : ∀ v ∈ Icc s V₀, H v ≤ X →
      rd (b,H v) = rd' (b,K v) ∧ φd (b,H v) = φd' (b,K v))
    (hSlope : ∀ v ∈ Icc b (min X Y), 0 < partialV d.domain d.radius (b,v)) :
    ∀ u ∈ Icc (max a a') b, ∀ v ∈ Icc l V₀,
      (u,H v) ∈ d.domain → (u,K v) ∈ e.domain →
      d.lapse (u,H v)*derivWithin H (Icc l V₀) v =
        e.lapse (u,K v)*derivWithin K (Icc l V₀) v ∧
      d.radius (u,H v) = e.radius (u,K v) ∧
      d.scalar (u,H v) = e.scalar (u,K v) := by
  let g := K ∘ Hi
  have hg := BnChainA.bnc01_diffeomorphism_comp hH.symm hK
  have hComp (v : ℝ) (hv : v ∈ Icc l V₀) : g (H v) = K v :=
    congrArg K (hH.leftInvOn hv)
  have hs : s ∈ Icc l V₀ := ⟨hls,hsV⟩
  have hFix : EqOn g id (Icc a' b) := by
    intro x hx
    have hx' : x ∈ Icc a' Y := ⟨hx.1,hx.2.trans (hX.trans_le (min_le_right X Y)).le⟩
    have hInv := hH.mapsTo_inv hx'
    have hle := (hH.strictMonoOn.le_iff_le hInv hs).mp (by
      rw [hH.rightInvOn hx',hHs]; exact hx.2)
    exact (hPrefix ⟨hInv.1,hle⟩).symm.trans (hH.rightInvOn hx')
  have hOut (x : ℝ) (hx : x ∈ Icc b (min X Y)) :
      rd (b,x) = rd' (b,g x) ∧ φd (b,x) = φd' (b,g x) := by
    have hx' : x ∈ Icc a' Y :=
      ⟨((le_max_right a a').trans ha.le).trans hx.1,hx.2.trans (min_le_right X Y)⟩
    have hInv := hH.mapsTo_inv hx'
    have hle := (hH.strictMonoOn.le_iff_le hs hInv).mp (by
      rw [hH.rightInvOn hx',hHs]; exact hx.1)
    simpa only [hH.rightInvOn hx', g, Function.comp_apply] using
      hData (Hi x) ⟨hle,hInv.2⟩ (by rw [hH.rightInvOn hx']; exact hx.2.trans (min_le_left X Y))
  obtain ⟨hL,hr,hφ⟩ := mixedDevelopment_agreement_after_gauge_change hΛ ha hX hg hFix d e
    hOut hSlope
  intro u hu v hv hd he
  have hp : (u,H v) ∈ d.domain ∩
      ((fun p : ℝ × ℝ => (p.1,g p.2)) ⁻¹' e.domain ∩ kM a' b Y) := by
    have hmem := d.sub hd
    exact ⟨hd,by change (u,g (H v)) ∈ e.domain; rwa [hComp v hv],
      ⟨(le_max_right a a').trans hu.1,hu.2,hmem.2.2.1,(hH.mapsTo hv).2⟩⟩
  have hJac : derivWithin g (Icc a' Y) (H v)*derivWithin H (Icc l V₀) v =
      derivWithin K (Icc l V₀) v := by
    have hc := (hg.hasDerivWithinAt (by norm_num) (hH.mapsTo hv)).comp v
      (hH.hasDerivWithinAt (by norm_num) hv) hH.mapsTo
    exact ((hc.congr (fun x hx => (hComp x hx).symm) (hComp v hv).symm).derivWithin
      (hH.uniqueDiffOn _ hv)).symm
  have hLp := hL hp
  change d.lapse (u,H v) = e.lapse (u,g (H v))*derivWithin g (Icc a' Y) (H v) at hLp
  refine ⟨by rw [hLp,hComp v hv,mul_assoc,hJac],?_,?_⟩
  · have h := hr hp
    change d.radius (u,H v) = e.radius (u,g (H v)) at h
    simpa only [hComp v hv] using h
  · have h := hφ hp
    change d.scalar (u,H v) = e.scalar (u,g (H v)) at h
    simpa only [hComp v hv] using h

end CriticalCollapse.Remainder
