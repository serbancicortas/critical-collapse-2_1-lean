module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Gt36Q.Gluing
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.NonColl.TriangleDevelopment
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section
namespace CriticalCollapse.NonColl

open Set DoubleNull Geom Gt36Q.Gluing

/-- Graph node BN-11(iii) (BRANCH-NEGATIVE L.351–353). Transport a closed
diagonal-centre piece by the same interval chart in both null directions.
The lapse formula uses the derivative on the common chart interval. -/
theorem bn11_transportClosedPiece
    {Λ a t b A T B : ℝ} {f fi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a ≤ t) (htb : t ≤ b)
    (hf : IsIncrDiffeoOn 4 f fi (Icc a b) (Icc A B))
    (ha : f a = A) (ht : f t = T) (hb : f b = B)
    (hs : IsDoubleNullSolution 3 Λ (kM a t b) Ω r φ)
    (hc : GluingRegularCentre Λ (kM a t b) Ω r) :
    let pull := fun p : ℝ × ℝ => (fi p.1, fi p.2)
    let Ωm := fun p : ℝ × ℝ => Ω (pull p) /
      (derivWithin f (Icc a b) (fi p.1) * derivWithin f (Icc a b) (fi p.2))
    IsDoubleNullSolution 3 Λ (kM A T B) Ωm (r ∘ pull) (φ ∘ pull) ∧
    GluingRegularCentre Λ (kM A T B) Ωm (r ∘ pull) := by
  intro pull Ωm
  have hsub (q : ℝ × ℝ) (hq : q ∈ kM a t b) :
      q ∈ Icc a b ×ˢ Icc a b :=
    ⟨⟨hq.1, hq.2.1.trans htb⟩, ⟨hq.1.trans hq.2.2.1, hq.2.2.2⟩⟩
  have hleft : a ∈ Icc a b := ⟨le_rfl, hat.trans htb⟩
  have hcut : t ∈ Icc a b := ⟨hat, htb⟩
  have hright : b ∈ Icc a b := ⟨hat.trans htb, le_rfl⟩
  have hTB : T ≤ B := by
    rw [← ht, ← hb]
    exact hf.strictMonoOn.monotoneOn hcut hright htb
  have hm : MapsTo (fun q : ℝ × ℝ => (f q.1, f q.2)) (kM a t b) (kM A T B) := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := hsub q hq
    refine ⟨?_, ?_, hf.strictMonoOn.monotoneOn h₁ h₂ hq.2.2.1, ?_⟩
    · rw [← ha]; exact hf.strictMonoOn.monotoneOn hleft h₁ hq.1
    · rw [← ht]; exact hf.strictMonoOn.monotoneOn h₁ hcut hq.2.1
    · rw [← hb]; exact hf.strictMonoOn.monotoneOn h₂ hright hq.2.2.2
  have hpre (p : ℝ × ℝ) (hp : p ∈ kM A T B) : pull p ∈ kM a t b := by
    have hp₁ : p.1 ∈ Icc A B := ⟨hp.1, hp.2.1.trans hTB⟩
    have hp₂ : p.2 ∈ Icc A B := ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩
    have h₁ := hf.mapsTo_inv hp₁
    have h₂ := hf.mapsTo_inv hp₂
    refine ⟨h₁.1, (hf.strictMonoOn.le_iff_le h₁ hcut).mp ?_, ?_, h₂.2⟩
    · rw [hf.rightInvOn hp₁, ht]; exact hp.2.1
    · apply (hf.strictMonoOn.le_iff_le h₁ h₂).mp
      rw [hf.rightInvOn hp₁, hf.rightInvOn hp₂]
      exact hp.2.2.1
  have hpreInv (p : ℝ × ℝ) (hp : p ∈ kM A T B) :
      (f (pull p).1, f (pull p).2) = p := by
    exact Prod.ext (hf.rightInvOn ⟨hp.1, hp.2.1.trans hTB⟩)
      (hf.rightInvOn ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩)
  have hD : kM A T B = (fun q : ℝ × ℝ => (f q.1, f q.2)) '' kM a t b := by
    ext p
    exact ⟨fun hp => ⟨pull p, hpre p hp, hpreInv p hp⟩, fun ⟨q,hq,he⟩ => he ▸ hm hq⟩
  have hfields (q : ℝ × ℝ) (hq : q ∈ kM a t b) :
      pull (f q.1, f q.2) = q :=
    Prod.ext (hf.leftInvOn (hsub q hq).1) (hf.leftInvOn (hsub q hq).2)
  have hcG := gt32_nullReparamCovariance (k := 3) (Λ := Λ) (r := r ∘ pull)
    (φ := φ ∘ pull) (Ω2 := Ωm) hf hf (fun q hq => hsub q hq) hD
    (fun q hq => congrArg r (hfields q hq)) (fun q hq => congrArg φ (hfields q hq))
    (by
      intro q hq
      dsimp only [Ωm, pull, Prod.fst, Prod.snd]
      rw [hf.leftInvOn (hsub q hq).1, hf.leftInvOn (hsub q hq).2])
  have hmass := hcG.2.2.1 hs
  refine ⟨hcG.1.mpr hs, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    exact hc.radiusZero (fi x) (hpre (x,x) hx)
  · intro p hp hpLt
    exact hc.radiusPositive _ (hpre p hp)
      (hf.symm.strictMonoOn ⟨hp.1, hp.2.1.trans hTB⟩
        ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩ hpLt)
  · intro x hx
    have hm0 := (hmass (pull (x,x)) (hpre (x,x) hx)).1
    rw [hpreInv (x,x) hx] at hm0
    rw [hm0]
    exact hc.massZero (fi x) (hpre (x,x) hx)

/-- Twice the radius on a closed untrapped cone, with radius zero at
its vertex, gives the model chart and its within-domain derivative. -/
private theorem twiceRadiusChart
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 4 r D)
    (hcone : MapsTo (fun v => (a,v)) (Icc a b) D)
    (hz : r (a,a) = 0)
    (hp : ∀ v ∈ Icc a b, 0 < partialV D r (a,v)) :
    let f := fun v => 2 * r (a,v)
    IsIncrDiffeoOn 4 f (Function.invFunOn f (Icc a b)) (Icc a b) (Icc 0 (f b)) ∧
    (∀ v ∈ Icc a b, derivWithin f (Icc a b) v = 2 * partialV D r (a,v)) := by
  intro f
  have hcd : ContDiffOn ℝ 4 f (Icc a b) :=
    contDiffOn_const.mul (hr.comp (by fun_prop) hcone)
  have hd (v : ℝ) (hv : v ∈ Icc a b) :
      derivWithin f (Icc a b) v = 2 * partialV D r (a,v) := by
    have hvD := (hr.differentiableOn (by norm_num)) _ (hcone hv)
    exact ((Bnc181.hasDerivWithinAt_slice_v hvD hcone).const_mul 2).derivWithin
      (uniqueDiffOn_Icc hab v hv)
  have hf := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
    hcd (by norm_num) (fun v hv => hd v hv ▸ mul_pos (by norm_num) (hp v hv))
  have hIm := hcd.continuousOn.image_Icc_of_monotoneOn hab.le hf.strictMonoOn.monotoneOn
  have hfa : f a = 0 := by simp [f,hz]
  rw [hfa] at hIm
  exact ⟨hIm ▸ hf, hd⟩

/-- Restrict a closed-interval chart to its terminal subinterval. The
inverse itself is unchanged on the restricted image. -/
private theorem terminalChart {a t b A B : ℝ} {f fi : ℝ → ℝ}
    (hat : a ≤ t) (htb : t < b)
    (hf : IsIncrDiffeoOn 4 f fi (Icc a b) (Icc A B)) :
    IsIncrDiffeoOn 4 f fi (Icc t b) (Icc (f t) B) := by
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc hat le_rfl
  have ht : t ∈ Icc a b := ⟨hat, htb.le⟩
  have hsub' : Icc (f t) B ⊆ Icc A B := Icc_subset_Icc (hf.mapsTo ht).1 le_rfl
  have hm : MapsTo f (Icc t b) (Icc (f t) B) := by
    intro x hx
    exact ⟨hf.strictMonoOn.monotoneOn ht (hsub hx) hx.1, (hf.mapsTo (hsub hx)).2⟩
  have hmi : MapsTo fi (Icc (f t) B) (Icc t b) := by
    intro y hy
    have hy' := hf.mapsTo_inv (hsub' hy)
    refine ⟨(hf.strictMonoOn.le_iff_le ht hy').mp ?_, hy'.2⟩
    rw [hf.rightInvOn (hsub' hy)]; exact hy.1
  exact ⟨ordConnected_Icc, ordConnected_Icc,
    ⟨t, ⟨le_rfl, htb.le⟩, b, ⟨htb.le, le_rfl⟩, htb.ne⟩, hm, hmi,
    fun _ hx => hf.leftInvOn (hsub hx), fun _ hy => hf.rightInvOn (hsub' hy),
    hf.contDiffOn.mono hsub, hf.contDiffOn_inv.mono hsub', hf.strictMonoOn.mono hsub⟩

/-- The composite chart supplies the inverse and regularity of the
forward map in BN-11(ii). -/
private theorem compChart {I J K : Set ℝ} {f fi g gi : ℝ → ℝ}
    (hf : IsIncrDiffeoOn 4 f fi I J) (hg : IsIncrDiffeoOn 4 g gi J K) :
    IsIncrDiffeoOn 4 (g ∘ f) (fi ∘ gi) I K :=
  ⟨hf.ordConnected, hg.ordConnected', hf.nontrivial, hg.mapsTo.comp hf.mapsTo,
    hf.mapsTo_inv.comp hg.mapsTo_inv,
    fun _ hx => by simp only [Function.comp_apply, hg.leftInvOn (hf.mapsTo hx), hf.leftInvOn hx],
    fun _ hx => by simp only [Function.comp_apply, hf.rightInvOn (hg.mapsTo_inv hx), hg.rightInvOn hx],
    hg.contDiffOn.comp hf.contDiffOn hf.mapsTo,
    hf.contDiffOn_inv.comp hg.contDiffOn_inv hg.mapsTo_inv,
    fun _ hx _ hy hxy => hg.strictMonoOn (hf.mapsTo hx) (hf.mapsTo hy) (hf.strictMonoOn hx hy hxy)⟩

/-- Graph node BN-11(i–iii) (BRANCH-NEGATIVE L.344–353).
Transport the physical backward piece by the initial cone radius and
the forward model-gauge piece by that same map composed with the
inverse matching-cone radius. This supplies the solutions and the
regular centres used in the common-gauge gluing argument. -/
theorem bn11_physicalPiecesInCommonGauge
    {Λ a t b ℓ : ℝ} {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b)
    (hB : IsDoubleNullSolution 3 Λ (kM a t b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle 0 ℓ) ΩF rF φF)
    (hCB : GluingRegularCentre Λ (kM a t b) ΩB rB)
    (hCF : GluingRegularCentre Λ (CentreExt.centreTriangle 0 ℓ) ΩF rF)
    (hInitial : ∀ v ∈ Icc a b, 0 < partialV (kM a t b) rB (a,v))
    (hMatching : ∀ v ∈ Icc t b, 0 < partialV (kM a t b) rB (t,v))
    (hWidth : 2 * rB (t,b) = ℓ) :
    let G := fun v => 2 * rB (a,v)
    let Gi := Function.invFunOn G (Icc a b)
    let g := fun v => 2 * rB (t,v)
    let gi := Function.invFunOn g (Icc t b)
    let H := G ∘ gi
    let Hi := g ∘ Gi
    let PB := fun p : ℝ × ℝ => (Gi p.1, Gi p.2)
    let PF := fun p : ℝ × ℝ => (Hi p.1, Hi p.2)
    let ΩBm := fun p : ℝ × ℝ => ΩB (PB p) /
      (derivWithin G (Icc a b) (Gi p.1) * derivWithin G (Icc a b) (Gi p.2))
    let ΩFm := fun p : ℝ × ℝ => ΩF (PF p) /
      (derivWithin H (Icc 0 ℓ) (Hi p.1) * derivWithin H (Icc 0 ℓ) (Hi p.2))
    IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 (G b)) ∧
    IsIncrDiffeoOn 4 g gi (Icc t b) (Icc 0 ℓ) ∧
    IsIncrDiffeoOn 4 H Hi (Icc 0 ℓ) (Icc (G t) (G b)) ∧
    G a = 0 ∧ H 0 = G t ∧ H ℓ = G b ∧
    IsDoubleNullSolution 3 Λ (centreLeftPiece 0 (G t) (G b)) ΩBm (rB ∘ PB) (φB ∘ PB) ∧
    GluingRegularCentre Λ (centreLeftPiece 0 (G t) (G b)) ΩBm (rB ∘ PB) ∧
    IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle (G t) (G b)) ΩFm (rF ∘ PF) (φF ∘ PF) ∧
    GluingRegularCentre Λ (CentreExt.centreTriangle (G t) (G b)) ΩFm (rF ∘ PF) ∧
    (∀ w ∈ Icc 0 (G b), rB (PB (0,w)) = w / 2 ∧ φB (PB (0,w)) = φB (a,Gi w)) := by
  intro G Gi g gi H Hi PB PF ΩBm ΩFm
  have hab := hat.trans htb
  have ha : G a = 0 := by
    simp [G, hCB.radiusZero a ⟨le_rfl,hat.le,le_rfl,hab.le⟩]
  have hg0 : g t = 0 := by
    simp [g, hCB.radiusZero t ⟨hat.le,le_rfl,le_rfl,htb.le⟩]
  obtain ⟨dG, _⟩ := twiceRadiusChart hab hB.2.2.2.1
    (fun v hv => ⟨le_rfl,hat.le,hv.1,hv.2⟩)
    (hCB.radiusZero a ⟨le_rfl,hat.le,le_rfl,hab.le⟩) hInitial
  obtain ⟨dg, _⟩ := twiceRadiusChart htb hB.2.2.2.1
    (fun v hv => ⟨hat.le,le_rfl,hv.1,hv.2⟩)
    (hCB.radiusZero t ⟨hat.le,le_rfl,le_rfl,htb.le⟩) hMatching
  change IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 (G b)) at dG
  change IsIncrDiffeoOn 4 g gi (Icc t b) (Icc 0 (g b)) at dg
  have hgb : g b = ℓ := hWidth
  rw [hgb] at dg
  have dH : IsIncrDiffeoOn 4 H Hi (Icc 0 ℓ) (Icc (G t) (G b)) :=
    compChart dg.symm (terminalChart hat.le htb dG)
  have hH₀ : H 0 = G t := by
    change G (gi 0) = G t
    rw [← hg0, dg.leftInvOn ⟨le_rfl, htb.le⟩]
  have hHℓ : H ℓ = G b := by
    change G (gi ℓ) = G b
    rw [← hgb, dg.leftInvOn ⟨htb.le, le_rfl⟩]
  have hℓ : 0 < ℓ := by
    rw [← hgb, ← hg0]
    exact dg.strictMonoOn ⟨le_rfl,htb.le⟩ ⟨htb.le,le_rfl⟩ htb
  have htri (x y : ℝ) : kM x y y = CentreExt.centreTriangle x y := by
    ext p
    exact ⟨fun hp => ⟨hp.1,hp.2.2⟩, fun hp => ⟨hp.1,hp.2.1.trans hp.2.2,hp.2⟩⟩
  have hleft : kM 0 (G t) (G b) = centreLeftPiece 0 (G t) (G b) := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩, fun hp => ⟨hp.1.1,hp.2,hp.1.2⟩⟩
  obtain ⟨hBm,hCBm⟩ := bn11_transportClosedPiece hat.le htb.le dG ha rfl rfl hB hCB
  obtain ⟨hFm,hCFm⟩ := bn11_transportClosedPiece hℓ.le le_rfl dH hH₀ hHℓ hHℓ
    ((htri 0 ℓ).symm ▸ hF) ((htri 0 ℓ).symm ▸ hCF)
  refine ⟨dG,dg,dH,ha,hH₀,hHℓ,hleft ▸ hBm,hleft ▸ hCBm,
    htri _ _ ▸ hFm,htri _ _ ▸ hCFm,?_⟩
  intro w hw
  have ha' : Gi 0 = a := by
    rw [← ha]; exact dG.leftInvOn ⟨le_rfl,hab.le⟩
  have hGw := dG.rightInvOn hw
  change 2 * rB (a,Gi w) = w at hGw
  change rB (Gi 0,Gi w) = w / 2 ∧ φB (Gi 0,Gi w) = φB (a,Gi w)
  rw [ha']
  exact ⟨by linarith, rfl⟩

/-- The Raychaudhuri equation and regular-centre normalization force
the lapse on a shared untrapped outgoing cone from its radius and scalar. -/
private theorem commonConeLapse
    {Λ A T B : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hAT : A < T) (hTB : T < B)
    (hL : IsDoubleNullSolution 3 Λ (centreLeftPiece A T B) ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle T B) ΩR rR φR)
    (hCL : GluingRegularCentre Λ (centreLeftPiece A T B) ΩL rL)
    (hCR : GluingRegularCentre Λ (CentreExt.centreTriangle T B) ΩR rR)
    (hr : EqOn (fun w => rL (T,w)) (fun w => rR (T,w)) (Icc T B))
    (hφ : EqOn (fun w => φL (T,w)) (fun w => φR (T,w)) (Icc T B))
    (hp : ∀ w ∈ Icc T B, 0 < partialV (centreLeftPiece A T B) rL (T,w)) :
    EqOn (fun w => ΩL (T,w)) (fun w => ΩR (T,w)) (Icc T B) := by
  let I := Icc T B
  let L := centreLeftPiece A T B
  let R := CentreExt.centreTriangle T B
  have hTL : MapsTo (fun w => (T,w)) I L :=
    fun _ hw => ⟨⟨hAT.le,hw.1,hw.2⟩,by change T ≤ T; exact le_rfl⟩
  have hTR : MapsTo (fun w => (T,w)) I R := fun _ hw => ⟨le_rfl,hw.1,hw.2⟩
  have hslice {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hC : ContDiffOn ℝ 1 f D) (hT : MapsTo (fun w => (T,w)) I D)
      {w : ℝ} (hw : w ∈ I) :
      HasDerivWithinAt (fun v => f (T,v)) (partialV D f (T,w)) I w :=
    Bnc181.hasDerivWithinAt_slice_v (hC.differentiableOn one_ne_zero _ (hT hw)) hT
  have he {fL fR : ℝ × ℝ → ℝ}
      (hfL : ContDiffOn ℝ 1 fL L) (hfR : ContDiffOn ℝ 1 fR R)
      (hf : EqOn (fun w => fL (T,w)) (fun w => fR (T,w)) I)
      {w : ℝ} (hw : w ∈ I) : partialV L fL (T,w) = partialV R fR (T,w) :=
    (uniqueDiffOn_Icc hTB w hw).eq_deriv I
      ((hslice hfL hTL hw).congr (fun v hv => (hf hv).symm) (hf hw).symm)
      (hslice hfR hTR hw)
  have her {w : ℝ} (hw : w ∈ I) : partialV L rL (T,w) = partialV R rR (T,w) :=
    he (hL.2.2.2.1.of_le (by norm_num)) (hR.2.2.2.1.of_le (by norm_num)) hr hw
  have heφ {w : ℝ} (hw : w ∈ I) : partialV L φL (T,w) = partialV R φR (T,w) :=
    he (hL.2.2.2.2.1.of_le (by norm_num)) (hR.2.2.2.2.1.of_le (by norm_num)) hφ hw
  have hlog {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
      (hT : MapsTo (fun w => (T,w)) I D) {w : ℝ} (hw : w ∈ I)
      (hpos : 0 < partialV D r (T,w)) :
      HasDerivWithinAt (fun v => Real.log ((Ω (T,v))⁻¹ * partialV D r (T,v)))
        (-(r (T,w) * partialV D φ (T,w) ^ 2 / partialV D r (T,w))) I w := by
    have hO := hs.2.2.2.2.2.1 _ (hT hw)
    have hinv : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹) D :=
      (hs.2.2.1.of_le (by norm_num)).inv fun p hp => (hs.2.2.2.2.2.1 p hp).ne'
    have hrv := DoubleNull.contDiffOn_partialV (n := 1)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
    have hq := hslice (hinv.mul hrv) hT hw
    rw [(hs.2.2.2.2.2.2 _ (hT hw)).2.2.2.2] at hq
    refine (hq.log (mul_pos (inv_pos.mpr hO) hpos).ne').congr_deriv ?_
    field_simp [hO.ne',hpos.ne']
  let qL := fun w => (ΩL (T,w))⁻¹ * partialV L rL (T,w)
  let qR := fun w => (ΩR (T,w))⁻¹ * partialV R rR (T,w)
  have hlogL (w : ℝ) (hw : w ∈ I) :=
    hlog hL hTL hw (hp w hw)
  have hlogR (w : ℝ) (hw : w ∈ I) :
      HasDerivWithinAt (fun v => Real.log (qR v))
        (-(rL (T,w) * partialV L φL (T,w) ^ 2 / partialV L rL (T,w))) I w := by
    rw [show rL (T,w) = rR (T,w) from hr hw, heφ hw, her hw]
    exact hlog hR hTR hw (her hw ▸ hp w hw)
  have h0 : T ∈ I := ⟨le_rfl,hTB.le⟩
  obtain ⟨G⟩ := C3xK.bn09_triangular_geometry hAT hTB
  have hOL := (BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hL hCL G.sideL G.segmentsL) (hTL h0)).2.2.1
  have hOR := (BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hR hCR G.sideR G.segmentsR) (hTR h0)).2.2.1
  change ΩL (T,T) = 4 * partialV L rL (T,T) ^ 2 at hOL
  change ΩR (T,T) = 4 * partialV R rR (T,T) ^ 2 at hOR
  have hf0 : Real.log (qL T) = Real.log (qR T) := by
    simp only [qL,qR,hOL,hOR,her h0]
  have hlogs : EqOn (fun w => Real.log (qL w)) (fun w => Real.log (qR w)) I :=
    eq_of_has_deriv_right_eq
      (fun w hw => (hlogL w (Ico_subset_Icc_self hw)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hw))
      (fun w hw => (hlogR w (Ico_subset_Icc_self hw)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hw))
      (fun w hw => (hlogL w hw).continuousWithinAt)
      (fun w hw => (hlogR w hw).continuousWithinAt) hf0
  intro w hw
  have hOLp := hL.2.2.2.2.2.1 _ (hTL hw)
  have hORp := hR.2.2.2.2.2.1 _ (hTR hw)
  have hq := congrArg Real.exp (hlogs hw)
  rw [Real.exp_log (mul_pos (inv_pos.mpr hOLp) (hp w hw)),
    Real.exp_log (mul_pos (inv_pos.mpr hORp) (her hw ▸ hp w hw))] at hq
  change (ΩL (T,w))⁻¹ * partialV L rL (T,w) =
    (ΩR (T,w))⁻¹ * partialV R rR (T,w) at hq
  rw [← her hw] at hq
  have hh := mul_right_cancel₀ (hp w hw).ne' hq
  exact inv_injective hh

/-- Graph node BN-12 (BRANCH-NEGATIVE L.357–368). Given the physical
backward piece and its forward development in the forward model gauge,
use the specified BN-11 maps to glue along the matching outgoing data.
The input cone equalities express the same radius and scalar in the two original
charts. Raychaudhuri and the regular centres identify the lapse. The scalar on the resulting initial cone is the physical
backward scalar at equal area radius. Landed GT-06 supplies the
normalized Raychaudhuri lapse on the truncated initial cone. -/
theorem bn12_development_of_physicalPieces
    {Λ a t b ℓ rIn : ℝ} {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b)
    (hB : IsDoubleNullSolution 3 Λ (kM a t b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle 0 ℓ) ΩF rF φF)
    (hCB : GluingRegularCentre Λ (kM a t b) ΩB rB)
    (hCF : GluingRegularCentre Λ (CentreExt.centreTriangle 0 ℓ) ΩF rF)
    (hInitial : ∀ v ∈ Icc a b, 0 < partialV (kM a t b) rB (a,v))
    (hMatching : ∀ v ∈ Icc t b, 0 < partialV (kM a t b) rB (t,v))
    (hWidth : 2 * rB (t,b) = ℓ)
    (hrIn : 0 < rIn) (hcover : rIn ≤ rB (a,b))
    (hCone : let g := fun v => 2 * rB (t,v)
      ∀ v ∈ Icc t b,
        rF (0,g v) = rB (t,v) ∧ φF (0,g v) = φB (t,v)) :
    let G := fun v => 2 * rB (a,v)
    let Gi := Function.invFunOn G (Icc a b)
    let d := fun ρ => φB (a,Gi (2 * ρ))
    (∀ ρ ∈ Icc 0 rIn,
      d ρ = φB (a,Function.invFunOn (fun v => rB (a,v)) (Icc a b) ρ)) ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn d (domainOfDependence rIn) Ω r φ ∧
      Ω (0,0) = 1 ∧
      ∀ w ∈ Icc 0 (2 * rIn),
        Ω (0,w) = Real.exp (∫ s in 0..(w / 2),
          s * (derivWithin d (Icc 0 rIn) s) ^ 2) := by
  intro G Gi d
  let g := fun v => 2 * rB (t,v)
  let gi := Function.invFunOn g (Icc t b)
  let H := G ∘ gi
  let Hi := g ∘ Gi
  let PB := fun p : ℝ × ℝ => (Gi p.1, Gi p.2)
  let PF := fun p : ℝ × ℝ => (Hi p.1, Hi p.2)
  let ΩBm := fun p : ℝ × ℝ => ΩB (PB p) /
    (derivWithin G (Icc a b) (Gi p.1) * derivWithin G (Icc a b) (Gi p.2))
  let ΩFm := fun p : ℝ × ℝ => ΩF (PF p) /
    (derivWithin H (Icc 0 ℓ) (Hi p.1) * derivWithin H (Icc 0 ℓ) (Hi p.2))
  obtain ⟨dG,_,_,hGa,_,_,hBm,hCBm,hFm,hCFm,hData⟩ :=
    bn11_physicalPiecesInCommonGauge hat htb hB hF hCB hCF hInitial hMatching hWidth
  change IsIncrDiffeoOn 4 G Gi (Icc a b) (Icc 0 (G b)) at dG
  change IsDoubleNullSolution 3 Λ (centreLeftPiece 0 (G t) (G b))
    ΩBm (rB ∘ PB) (φB ∘ PB) at hBm
  change IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle (G t) (G b))
    ΩFm (rF ∘ PF) (φF ∘ PF) at hFm
  change G a = 0 at hGa
  have ht : t ∈ Icc t b := ⟨le_rfl,htb.le⟩
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc hat.le le_rfl
  have hGt : 0 < G t := by
    rw [← hGa]
    exact dG.strictMonoOn ⟨le_rfl,(hat.trans htb).le⟩ (hsub ht) hat
  have hGtGb : G t < G b :=
    dG.strictMonoOn (hsub ht) ⟨(hat.trans htb).le,le_rfl⟩ htb
  have hRGb : 2 * rIn ≤ G b := mul_le_mul_of_nonneg_left hcover (by norm_num)
  have hgt : g t = 0 := by
    simp [g, hCB.radiusZero t ⟨hat.le,le_rfl,le_rfl,htb.le⟩]
  have hmatch (w : ℝ) (hw : w ∈ Icc (G t) (G b)) :
      rB (PB (G t,w)) = rF (PF (G t,w)) ∧ φB (PB (G t,w)) = φF (PF (G t,w)) := by
    let v := Gi w
    have hv : v ∈ Icc t b := (terminalChart hat.le htb dG).mapsTo_inv hw
    have hGi : Gi (G t) = t := dG.leftInvOn (hsub ht)
    have hPB : PB (G t,w) = (t,v) := Prod.ext hGi rfl
    have hPF : PF (G t,w) = (0,g v) := by
      exact Prod.ext (by change g (Gi (G t)) = 0; rw [hGi,hgt]) rfl
    obtain ⟨hr,hφ⟩ := hCone v hv
    rw [hPB,hPF]
    exact ⟨hr.symm,hφ.symm⟩
  have hmPos (w : ℝ) (hw : w ∈ Icc (G t) (G b)) :
      0 < partialV (centreLeftPiece 0 (G t) (G b)) (rB ∘ PB) (G t,w) := by
    have dt := terminalChart hat.le htb dG
    have hseg : MapsTo (fun v => (t,v)) (Icc t b) (kM a t b) :=
      fun _ hv => ⟨hat.le,le_rfl,hv.1,hv.2⟩
    have hsegm : MapsTo (fun v => (G t,v)) (Icc (G t) (G b))
        (centreLeftPiece 0 (G t) (G b)) :=
      fun _ hv => ⟨⟨hGt.le,hv.1,hv.2⟩,by change G t ≤ G t; exact le_rfl⟩
    have hrBm : ContDiffOn ℝ 4 (rB ∘ PB) (centreLeftPiece 0 (G t) (G b)) := hBm.2.2.2.1
    have hdM := Bnc181.hasDerivWithinAt_slice_v
      (hrBm.differentiableOn (by norm_num) _ (hsegm hw)) hsegm
    have hdB := Bnc181.hasDerivWithinAt_slice_v
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hseg (dt.mapsTo_inv hw))) hseg
    have hc := hdB.comp w (dt.symm.hasDerivWithinAt (by norm_num) hw) dt.mapsTo_inv
    have he (x : ℝ) :
        (rB ∘ PB) (G t,x) = ((fun v => rB (t,v)) ∘ Gi) x := by
      change rB (Gi (G t),Gi x) = rB (t,Gi x)
      rw [dG.leftInvOn (hsub ht)]
    have hder := (uniqueDiffOn_Icc hGtGb w hw).eq_deriv (Icc (G t) (G b))
      hdM (hc.congr (fun x _ => he x) (he w))
    rw [hder]
    exact mul_pos (hMatching _ (dt.mapsTo_inv hw)) (dt.symm.derivWithin_pos (by norm_num) hw)
  have hΩmatch := commonConeLapse hGt hGtGb hBm hFm hCBm hCFm
    (fun w hw => (hmatch w hw).1) (fun w hw => (hmatch w hw).2) hmPos
  have hconeData (p : ℝ × ℝ) (hp : p ∈ initialCone (rB (a,b))) :
      (rB ∘ PB) p = p.2 / 2 ∧ (φB ∘ PB) p = d (p.2 / 2) := by
    have hw : p.2 ∈ Icc 0 (G b) := hp.2
    obtain ⟨hr,hφ⟩ := hData p.2 hw
    change rB (PB (0,p.2)) = p.2 / 2 at hr
    change φB (PB (0,p.2)) = φB (a,Gi p.2) at hφ
    have he : (0,p.2) = p := Prod.ext hp.1.symm rfl
    rw [he] at hr hφ
    refine ⟨hr, ?_⟩
    change φB (PB p) = φB (a,Gi (2 * (p.2 / 2)))
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hφ
  obtain ⟨Ω,r,φ,_,_,_,_,_,_,hWhole⟩ :=
    bn12_development_of_commonGauge hGt hGtGb le_rfl hBm hFm hCBm hCFm
      (fun w hw => ⟨hΩmatch hw, hmatch w hw⟩) hconeData
  have hDev := GtCore148.gt19_restrict hWhole hrIn hcover (g := d) (fun _ _ => rfl)
  have hsmall : domainOfDependence rIn ⊆ domainOfDependence (rB (a,b)) := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans hRGb⟩
  rw [inter_eq_right.mpr hsmall] at hDev
  refine ⟨?_, Ω,r,φ,hDev,Gt06b.gt06_coneOmegaAtCorner hDev,
    fun _ hw => Gt06b.gt06_coneOmegaFormula hDev hw⟩
  intro ρ hρ
  have hw : 2 * ρ ∈ Icc 0 (G b) :=
    ⟨mul_nonneg (by norm_num) hρ.1,
      (mul_le_mul_of_nonneg_left hρ.2 (by norm_num)).trans hRGb⟩
  have hGi := dG.rightInvOn hw
  have hR : rB (a,Gi (2 * ρ)) = ρ := by
    change 2 * rB (a,Gi (2 * ρ)) = 2 * ρ at hGi
    linarith
  obtain ⟨hv, hvR⟩ := Function.invFunOn_pos
    (f := fun v => rB (a,v)) (s := Icc a b) ⟨Gi (2 * ρ), dG.mapsTo_inv hw, hR⟩
  have he := dG.strictMonoOn.injOn (dG.mapsTo_inv hw) hv (by
    change 2 * rB (a,Gi (2 * ρ)) =
      2 * rB (a,Function.invFunOn (fun v => rB (a,v)) (Icc a b) ρ)
    rw [hR, hvR])
  exact congrArg (fun v => φB (a,v)) he

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(arXiv v1 L.2458–2459, BRANCH-NEGATIVE §3.8). The physical pieces determine
the same radial datum that occurs in the convergence premise. Gluing
and characteristic uniqueness give the maximal-domain conclusion for
each member below the common positive epsilon threshold. -/
theorem mainNoncollapsingProposition_inParticularFamily_of_physicalPieces
    {Λ a rIn εconv εdev : ℝ} {t b ℓ d₀ : ℝ → ℝ}
    {ΩB rB φB ΩF rF φF : ℝ → ℝ × ℝ → ℝ}
    (hrIn : 0 < rIn) (hεconv : 0 < εconv) (hεdev : 0 < εdev)
    (hConvergenceOnCIn :
      let d := fun lam ρ => φB (-lam) (a,Function.invFunOn
        (fun v => 2 * rB (-lam) (a,v)) (Icc a (b (-lam))) (2 * ρ))
      ∃ C > 0,
        ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
        ∀ ε ∈ Ioo (0 : ℝ) εconv,
          ContDiffOn ℝ 2 (d (-ε)) (Icc 0 rIn) ∧
          ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
            |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
              iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε)
    (hPieces : ∀ ε ∈ Ioo (0 : ℝ) εdev,
      let K := kM a (t ε) (b ε)
      let F := CentreExt.centreTriangle 0 (ℓ ε)
      let g := fun v => 2 * rB ε (t ε,v)
      a < t ε ∧ t ε < b ε ∧
      IsDoubleNullSolution 3 Λ K (ΩB ε) (rB ε) (φB ε) ∧
      IsDoubleNullSolution 3 Λ F (ΩF ε) (rF ε) (φF ε) ∧
      GluingRegularCentre Λ K (ΩB ε) (rB ε) ∧
      GluingRegularCentre Λ F (ΩF ε) (rF ε) ∧
      (∀ v ∈ Icc a (b ε), 0 < partialV K (rB ε) (a,v)) ∧
      (∀ v ∈ Icc (t ε) (b ε), 0 < partialV K (rB ε) (t ε,v)) ∧
      g (b ε) = ℓ ε ∧ rIn ≤ rB ε (a,b ε) ∧
      ∀ v ∈ Icc (t ε) (b ε),
        rF ε (0,g v) = rB ε (t ε,v) ∧ φF ε (0,g v) = φB ε (t ε,v)) :
    let d := fun lam ρ => φB (-lam) (a,Function.invFunOn
      (fun v => 2 * rB (-lam) (a,v)) (Icc a (b (-lam))) (2 * ρ))
    let εfam := min εconv εdev
    ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ), ContDiffOn ℝ 2 (d lam) (Icc 0 rIn)) ∧
    (∀ δ > 0, ∃ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| < δ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω r φ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω r φ →
        D = domainOfDependence rIn ∧ ¬ FormsSingularity rIn D ∧
        (∀ p ∈ domainOfDependence rIn, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
        (∀ p ∈ domainOfDependence rIn, p ∈ centerLine → hawkingMass Λ D Ω r p = 0)) := by
  intro d εfam
  obtain ⟨C,hC,hd₀,hConv⟩ := hConvergenceOnCIn
  apply mainNoncollapsingProposition_inParticularFamily_of_inputs (lt_min hεconv hεdev)
    ⟨C,hC,hd₀,fun ε hε => hConv ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩⟩
  intro lam hlam
  have hε : -lam ∈ Ioo (0 : ℝ) εdev :=
    ⟨neg_pos.mpr hlam.2,(neg_lt.mpr hlam.1).trans_le (min_le_right _ _)⟩
  obtain ⟨hat,htb,hB,hF,hCB,hCF,hInitial,hMatching,hWidth,hcover,hCone⟩ := hPieces (-lam) hε
  obtain ⟨_,Ω,r,φ,hDev,_,_⟩ :=
    bn12_development_of_physicalPieces hat htb hB hF hCB hCF hInitial hMatching
      hWidth hrIn hcover hCone
  have hd : IsDevelopment 3 Λ rIn (d lam) (domainOfDependence rIn) Ω r φ := hDev
  obtain ⟨_,hMax,hEvery⟩ := bn13_maximality_of_triangle hd
  exact ⟨⟨domainOfDependence rIn,Ω,r,φ,hMax⟩,hEvery⟩

end CriticalCollapse.NonColl
