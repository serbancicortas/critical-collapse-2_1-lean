module

public import CriticalCollapse.Proofs.CondBND_THMp.RadiusJets
public import CriticalCollapse.Proofs.CondBND_THMp.ChartSplice
public import CriticalCollapse.Proofs.BnChainE.RadialChartTransport
public import CriticalCollapse.Proofs.CondBND_THMp.Radial
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function DoubleNull Bnc181 BnChainB BnChainE

set_option autoImplicit false

/-- The top radius trace inherits the universal outgoing jets of a normalized
polygon, including the right-hand derivatives at the vertex. -/
theorem bndThmp_polygon_top_radius_jets {Λ a t X : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htX : t < X)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a t X) Ω r φ)
    (hc : ∀ u ∈ Icc a t, r (u,u) = 0 ∧ Ω (u,u) = 1 ∧
      partialV (bnc04Domain a t X) r (u,u) = 1 / 2) :
    let f := fun v => r (t,v)
    let I := Icc t X
    f t = 0 ∧ iteratedDerivWithin 1 f I t = 1 / 2 ∧
      iteratedDerivWithin 2 f I t = 0 ∧ iteratedDerivWithin 3 f I t = -Λ / 4 ∧
      iteratedDerivWithin 4 f I t = 0 := by
  intro f I
  let D := bnc04Domain a t X
  have hdiag : {u : ℝ | (u,u) ∈ D} = Icc a t := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,le_rfl,h.2.trans htX.le⟩⟩
  have ht : (t,t) ∈ D := ⟨hat.le,le_rfl,le_rfl,htX.le⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    bndThmp_centre_radius_jets hs (Cext206.bn17_mem_closure_interior hat htX)
      (fun u hu => by
        rw [hdiag]
        exact uniqueDiffOn_Icc hat u ⟨hu.1,hu.2.1⟩)
      (fun u hu => hc u ⟨hu.1,hu.2.1⟩) ht
  have hm : MapsTo (fun v => (t,v)) I D := fun _ hv => ⟨hat.le,le_rfl,hv.1,hv.2⟩
  have hjet (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j f I t = (partialV D)^[j] r (t,t) :=
    bndThmp_outgoing_trace_jet htX hs.2.1 hm j (hs.2.2.2.1.of_le (by exact_mod_cast hj))
      ⟨le_rfl,htX.le⟩
  refine ⟨(hc t ⟨hat.le,le_rfl⟩).1, ?_, ?_, ?_, ?_⟩
  · exact (hjet 1 (by decide)).trans h₁
  · exact (hjet 2 (by decide)).trans h₂
  · exact (hjet 3 (by decide)).trans h₃
  · exact (hjet 4 (by decide)).trans h₄

/-- A prescribed outgoing chart on the top edge extends to the whole
normalized polygon when the target radius trace has the same vertex jets.
The transported solution retains the specified physical data and the
original area-radius scalar on the initial cone. -/
theorem bndThmp_transport_to_prescribed_chart
    {Λ a t X B ρmax : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {K Ki R O P g : ℝ → ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htX : t < X) (htB : t < B)
    (hρ : 0 < ρmax) (hreach : ρmax < r (a,X))
    (hK : IsIncrDiffeoOn 4 K Ki (Icc t B) (Icc t X))
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a t X) Ω r φ)
    (hp : ∀ p ∈ bnc04Domain a t X, 0 < partialV (bnc04Domain a t X) r p)
    (hc : ∀ u ∈ Icc a t, r (u,u) = 0 ∧ Ω (u,u) = 1 ∧
      partialV (bnc04Domain a t X) r (u,u) = 1 / 2 ∧ φ (u,u) = g u)
    (htop : ∀ v ∈ Icc t B, r (t,K v) = R v ∧
      Ω (t,K v) * derivWithin K (Icc t B) v = O v ∧ φ (t,K v) = P v)
    (hR : ContDiffOn ℝ 4 R (Icc t B))
    (hRp : ∀ v ∈ Icc t B, 0 < derivWithin R (Icc t B) v)
    (hRj : R t = 0 ∧ iteratedDerivWithin 1 R (Icc t B) t = 1 / 2 ∧
      iteratedDerivWithin 2 R (Icc t B) t = 0 ∧
      iteratedDerivWithin 3 R (Icc t B) t = -Λ / 4 ∧
      iteratedDerivWithin 4 R (Icc t B) t = 0) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      let D := bnc04Domain a t B
      IsDoubleNullSolution 3 Λ D Ω' r' φ' ∧
      (∀ p ∈ D, 0 < partialV D r' p) ∧
      (∀ u ∈ Icc a t, r' (u,u) = 0 ∧ Ω' (u,u) = 1 ∧
        partialV D r' (u,u) = 1 / 2 ∧ φ' (u,u) = g u) ∧
      (∀ v ∈ Icc t B, r' (t,v) = R v ∧ Ω' (t,v) = O v ∧ φ' (t,v) = P v) ∧
      ρmax < r' (a,B) ∧
      EqOn (coneDatum a a B r' φ') (coneDatum a a X r φ) (Icc 0 ρmax) := by
  let I := Icc a t
  let J := Icc a X
  let J' := Icc a B
  let D := bnc04Domain a t X
  let D' := bnc04Domain a t B
  let F := fun v => r (t,v)
  have htopdom : MapsTo (fun v => (t,v)) (Icc t X) D :=
    fun _ hv => ⟨hat.le,le_rfl,hv.1,hv.2⟩
  have hF : ContDiffOn ℝ 4 F (Icc t X) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htopdom
  have hFp (v : ℝ) (hv : v ∈ Icc t X) : 0 < derivWithin F (Icc t X) v := by
    rw [(GammaCe.trace_hasDerivWithinAt htopdom
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (htopdom hv))).derivWithin
      (uniqueDiffOn_Icc htX v hv)]
    exact hp _ (htopdom hv)
  have hKB : K B = X := by
    have hB : B ∈ Icc t B := ⟨htB.le,le_rfl⟩
    have hX : X ∈ Icc t X := ⟨htX.le,le_rfl⟩
    have hh := hK.strictMonoOn.monotoneOn (hK.mapsTo_inv hX) hB (hK.mapsTo_inv hX).2
    rw [hK.rightInvOn hX] at hh
    exact le_antisymm (hK.mapsTo hB).2 hh
  have hFB : F X = R B := by
    simpa only [F,hKB] using (htop B ⟨htB.le,le_rfl⟩).1
  obtain ⟨H,G,hH,hHl,hHt,hHr⟩ := bndThmp_chart_from_top_radius hΛ hat htX htB hF hR hFp hRp hFB
    (bndThmp_polygon_top_radius_jets hat htX hs
      (fun u hu => ⟨(hc u hu).1,(hc u hu).2.1,(hc u hu).2.2.1⟩)) hRj
  have hGl (u : ℝ) (hu : u ∈ I) : G u = u := by
    have hh := hH.leftInvOn (show u ∈ J from ⟨hu.1,hu.2.trans htX.le⟩)
    rw [hHl hu] at hh
    exact hh
  have hGK : EqOn G K (Icc t B) := by
    intro v hv
    have hx := hK.mapsTo hv
    have hxJ : K v ∈ J := ⟨hat.le.trans hx.1,hx.2⟩
    have he := hHr hx
    change R (H (K v)) = F (K v) at he
    have hmono : StrictMonoOn R (Icc t B) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hR.continuousOn
        (fun x hx => ((hR.differentiableOn (by norm_num) x (interior_subset hx)).hasDerivWithinAt).mono
          interior_subset) (fun x hx => hRp x (interior_subset hx))
    have heV := hmono.injOn (hHt hx) hv (he.trans (htop v hv).1)
    exact (congrArg G heV.symm).trans (hH.leftInvOn hxJ)
  have hGB := hGK (show B ∈ Icc t B from ⟨htB.le,le_rfl⟩)
  rw [hKB] at hGB
  have himage : D = (fun p : ℝ × ℝ => (id p.1,G p.2)) '' D' := by
    ext p
    constructor
    · intro hp'
      have hu : p.1 ∈ I := ⟨hp'.1,hp'.2.1⟩
      have hv : p.2 ∈ J := ⟨hp'.1.trans hp'.2.2.1,hp'.2.2.2⟩
      have hx : H p.2 ∈ J' := hH.mapsTo hv
      have hle := hH.strictMonoOn.monotoneOn (show p.1 ∈ J from ⟨hu.1,hu.2.trans htX.le⟩)
        hv hp'.2.2.1
      rw [hHl hu] at hle
      exact ⟨(p.1,H p.2),⟨hu.1,hu.2,hle,hx.2⟩,Prod.ext rfl (hH.leftInvOn hv)⟩
    · rintro ⟨q,hq,rfl⟩
      have hu : q.1 ∈ I := ⟨hq.1,hq.2.1⟩
      have hv : q.2 ∈ J' := ⟨hq.1.trans hq.2.2.1,hq.2.2.2⟩
      have hle := hH.symm.strictMonoOn.monotoneOn
        (show q.1 ∈ J' from ⟨hu.1,hu.2.trans htB.le⟩) hv hq.2.2.1
      rw [hGl _ hu] at hle
      exact ⟨hu.1,hu.2,hle,(hH.mapsTo_inv hv).2⟩
  have hid : IsIncrDiffeoOn 4 id id I I :=
    ⟨ordConnected_Icc,ordConnected_Icc,⟨a,⟨le_rfl,hat.le⟩,t,⟨hat.le,le_rfl⟩,hat.ne⟩,
      fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,contDiffOn_id,contDiffOn_id,
      fun _ _ _ _ h => h⟩
  have hrep : IsNullReparam 4 id id G H I I J' J D' D :=
    ⟨hid,hH.symm,fun _ hp' => ⟨⟨hp'.1,hp'.2.1⟩,hp'.1.trans hp'.2.2.1,hp'.2.2.2⟩,himage⟩
  let r' := fun p : ℝ × ℝ => r (p.1,G p.2)
  let φ' := fun p : ℝ × ℝ => φ (p.1,G p.2)
  let Ω' := fun p : ℝ × ℝ => Ω (p.1,G p.2) * derivWithin G J' p.2
  have hGd (v : ℝ) (hv : v ∈ J') : 0 < derivWithin G J' v :=
    hH.symm.derivWithin_pos (by norm_num) hv
  have hΩ (p : ℝ × ℝ) (hp' : p ∈ D') :
      Ω (id p.1,G p.2) = Ω' p / (derivWithin id I p.1 * derivWithin G J' p.2) := by
    rw [(hasDerivWithinAt_id p.1 I).derivWithin (hid.uniqueDiffOn _ (hrep.sub hp').1),one_mul]
    exact (mul_div_cancel_right₀ _ (hGd _ (hrep.sub hp').2).ne').symm
  have hs' : IsDoubleNullSolution 3 Λ D' Ω' r' φ' :=
    (isDoubleNullSolution_reparam_iff hrep (fun _ _ => rfl) (fun _ _ => rfl) hΩ).mp hs
  have hrV (p : ℝ × ℝ) (hp' : p ∈ D') :
      partialV D' r' p = derivWithin G J' p.2 * partialV D r (p.1,G p.2) := by
    obtain ⟨hpD,_⟩ := hrep.mem_image hp'
    have he := (partials_r_of_reparam (k := 3) (r := r') hrep.symm (by norm_num) hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) (fun q hq => by
        change r (q.1,G (H q.2)) = r q
        rw [hH.leftInvOn (hrep.symm.sub hq).2]) hpD).2
    change partialV D' r' (p.1,H (G p.2)) =
      derivWithin G J' (H (G p.2)) * partialV D r (p.1,G p.2) at he
    rwa [hH.rightInvOn (hrep.sub hp').2] at he
  have hpos (p : ℝ × ℝ) (hp' : p ∈ D') : 0 < partialV D' r' p := by
    rw [hrV p hp']
    exact mul_pos (hGd _ (hrep.sub hp').2) (hp _ (hrep.mem_image hp').1)
  have hc' (u : ℝ) (hu : u ∈ Icc a t) :
      r' (u,u) = 0 ∧ Ω' (u,u) = 1 ∧ partialV D' r' (u,u) = 1 / 2 ∧ φ' (u,u) = g u := by
    have hv : (u,u) ∈ D' := ⟨hu.1,hu.2,le_rfl,hu.2.trans htB.le⟩
    have hd : derivWithin G J' u = 1 := by
      rw [← derivWithin_subset (Icc_subset_Icc_right htB.le) (uniqueDiffOn_Icc hat u hu)
        (hH.contDiffOn_inv.differentiableOn (by norm_num) _ (hrep.sub hv).2),
        derivWithin_congr (fun z hz => hGl z hz) (hGl u hu)]
      exact (hasDerivWithinAt_id u I).derivWithin (uniqueDiffOn_Icc hat u hu)
    rw [hrV _ hv]
    simpa only [r',Ω',φ',hGl u hu,hd,mul_one,one_mul] using hc u hu
  have htop' (v : ℝ) (hv : v ∈ Icc t B) :
      r' (t,v) = R v ∧ Ω' (t,v) = O v ∧ φ' (t,v) = P v := by
    have hd : derivWithin G J' v = derivWithin K (Icc t B) v := by
      rw [← derivWithin_subset (Icc_subset_Icc_left hat.le) (uniqueDiffOn_Icc htB v hv)
        (hH.contDiffOn_inv.differentiableOn (by norm_num) v ⟨hat.le.trans hv.1,hv.2⟩)]
      exact derivWithin_congr hGK (hGK hv)
    simpa only [r',Ω',φ',hGK hv,hd] using htop v hv
  have hreach' : ρmax < r' (a,B) := by simpa only [r',hGB] using hreach
  obtain ⟨_,hbij,_,_⟩ := bndThmp_member_radial hat htX hρ hreach hs
    (hc a ⟨le_rfl,hat.le⟩).1 hp
  obtain ⟨hmono',_,_,_⟩ := bndThmp_member_radial hat htB hρ hreach' hs'
    (hc' a ⟨le_rfl,hat.le⟩).1 hpos
  refine ⟨Ω',r',φ',hs',hpos,hc',htop',hreach',?_⟩
  exact bndThmp_radial_datum_reparam
    (φI := fun v => φ (a,v)) (φJ := fun v => φ' (a,v)) hH.mapsTo
    (fun _ hv => hbij.surjOn (Icc_subset_Icc_right hreach.le hv)) hmono'.injOn
    (fun v hv => congrArg (fun z => r (a,z)) (hH.leftInvOn hv))
    (fun v hv => congrArg (fun z => φ (a,z)) (hH.leftInvOn hv))

end CriticalCollapse.Cond
