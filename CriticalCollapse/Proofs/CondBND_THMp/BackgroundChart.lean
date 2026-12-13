module

public import CriticalCollapse.Proofs.CondBND_THMp.CommonChart
public import CriticalCollapse.Proofs.CondBND_THMp.CentreMatching
public import CriticalCollapse.Proofs.BnChainE.CommonBackground
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function B0 BnChainA BnChainB BnChainE Bnc181 DoubleNull Elem

set_option autoImplicit false

/-- A single background chart works for the prescribed family, including
cutoffs anywhere in the closed nonnegative interval. Its top traces and
the members' area-radius data agree after the change of coordinate. -/
theorem bndThmp_common_prescribed_family
    {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ εa εb ρmax ν : ℝ}
    (hΛ : Λ < 0) (hV₀ : 0 < V₀) (hρ : 0 < ρmax)
    (ha : 0 < εa) (hab : εa < εb)
    (hν : ν ∈ Ioo (uEps εa) 0)
    (hleft : a < uEps εb)
    {K : ℝ → ℝ → ℝ} {cut X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hbg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rbg p)
    (hB : ∀ ε ∈ Ioo εa εb,
      let t := uEps ε
      let I := Icc (b0VGamma n t) (cut ε)
      let D := bnc04Domain a t (X ε)
      cut ε ∈ Icc 0 V₀ ∧ t < X ε ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) I) I (Icc t (X ε)) ∧
      IsDoubleNullSolution 3 Λ D (Ω ε) (r ε) (φ ε) ∧
      (∀ V ∈ I,
        let data := bndTopData (b0P n a V₀) Ωbg rbg φbg ε V
        r ε (t,K ε V) = data.1 ∧
        Ω ε (t,K ε V) * derivWithin (K ε) I V = Real.exp data.2.1 ∧
        φ ε (t,K ε V) = data.2.2) ∧
      (∀ u ∈ Icc a t, r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
        partialV D (r ε) (u,u) = 1 / 2 ∧ φ (ε) (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      ρmax < r ε (a,X ε)) :
    let H := bnc01CommonCoordinate n ν
    let Y := H ∘ cut
    ∃ Dbg Ωb rb φb,
      IsDoubleNullSolution 3 Λ Dbg Ωb rb φb ∧
      (∀ p ∈ Dbg, 0 < partialV Dbg rb p) ∧
      (∀ ε ∈ Ioo εa εb,
        a < uEps ε ∧ uEps ε < H 0 ∧ Y ε ∈ Icc (H 0) (H V₀) ∧
        bnc04Domain a (uEps ε) (H V₀) ⊆ Dbg) ∧
      ∃ Ω' r' φ' : ℝ → ℝ × ℝ → ℝ, ∀ ε ∈ Ioo εa εb,
        let t := uEps ε
        let D := bnc04Domain a t (Y ε)
        IsDoubleNullSolution 3 Λ D (Ω' ε) (r' ε) (φ' ε) ∧
        (∀ p ∈ D, 0 < partialV D (r' ε) p) ∧
        (∀ u ∈ Icc a t, r' ε (u,u) = 0 ∧ Ω' ε (u,u) = 1 ∧
          partialV D (r' ε) (u,u) = 1 / 2 ∧
          φ' ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
        (∀ v ∈ Icc t (Y ε),
          let d := bndTopData Dbg Ωb rb φb ε v
          r' ε (t,v) = d.1 ∧ Ω' ε (t,v) = Real.exp d.2.1 ∧ φ' ε (t,v) = d.2.2) ∧
        ρmax < r' ε (a,Y ε) ∧
        EqOn (coneDatum a a (Y ε) (r' ε) (φ' ε)) (coneDatum a a (X ε) (r ε) (φ ε)) (Icc 0 ρmax) := by
  intro H Y
  let A := b0VGamma n a
  let J := Icc A V₀
  let G := invFunOn H J
  let D₀ := b0P n a V₀
  let Dbg := (fun p : ℝ × ℝ => (p.1,H p.2)) '' D₀
  let Ωb := fun p : ℝ × ℝ => Ωbg (p.1,G p.2) / derivWithin H J (G p.2)
  let rb := fun p : ℝ × ℝ => rbg (p.1,G p.2)
  let φb := fun p : ℝ × ℝ => φbg (p.1,G p.2)
  let Jt := Ioo (uEps εb) (uEps εa)
  have hn' : 1 ≤ n := by omega
  have ha₀ : a < 0 := hleft.trans (uEps_neg (ha.trans hab))
  have hab₀ : A < V₀ := (b0Vchart_neg ha₀).trans hV₀
  have hH : IsIncrDiffeoOn 4 H G J (Icc (H A) (H V₀)) :=
    (bnc01_common_compact_charts hn' hν.2 hab₀).1
  have hglob := bnc01_common_smooth hn' hν.2
  have hHA : H A = a := bnc01_common_centre hn' hν.2
    (hleft.trans ((bn01_strictAntiOn ha (ha.trans hab) hab).trans hν.1)).le
  have htimes (ε : ℝ) (he : ε ∈ Ioo εa εb) : uEps ε ∈ Jt :=
    ⟨bn01_strictAntiOn (ha.trans he.1) (ha.trans hab) he.2,
      bn01_strictAntiOn ha (ha.trans he.1) he.1⟩
  have hγ (u : ℝ) (hu : u ∈ Jt) :
      b0VGamma n u ∈ J ∧ H (b0VGamma n u) = u := by
    have hu₀ := hu.2.trans (uEps_neg ha)
    exact ⟨⟨(b0Vchart_le_iff hn' ha₀ hu₀).2 (hleft.le.trans hu.1.le),
        (b0Vchart_neg hu₀).le.trans hV₀.le⟩,
      bnc01_common_centre hn' hν.2 (hu.2.trans hν.1).le⟩
  obtain ⟨hsol,hspos⟩ := bndData_common_background hn ha₀ hV₀ hν.2 hbg hslope
  have hbox (u : ℝ) (hu : u ∈ Jt) : bnc04Domain a u (H V₀) ⊆ Dbg := by
    intro p hp
    have hpn : p.1 < 0 := hp.2.1.trans_lt (hu.2.trans (uEps_neg ha))
    have hcentre : H (b0VGamma n p.1) = p.1 :=
      bnc01_common_centre hn' hν.2 (hp.2.1.trans (hu.2.trans hν.1).le)
    have hpI : p.2 ∈ Icc (H A) (H V₀) :=
      ⟨hHA.symm ▸ hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hG := hH.mapsTo_inv hpI
    have hGH := hH.rightInvOn hpI
    have hl : b0VGamma n p.1 ≤ G p.2 := by
      apply hglob.2.1.le_iff_le.mp
      change H (b0VGamma n p.1) ≤ H (G p.2)
      rw [hcentre,hGH]
      exact hp.2.2.1
    exact ⟨(p.1,G p.2),⟨hp.1,hpn,hl,hG.2⟩,Prod.ext rfl hGH⟩
  have hgeom (ε : ℝ) (he : ε ∈ Ioo εa εb) :
      a < uEps ε ∧ uEps ε < H 0 ∧ Y ε ∈ Icc (H 0) (H V₀) ∧
      bnc04Domain a (uEps ε) (H V₀) ⊆ Dbg := by
    have ht := htimes ε he
    have h₂ : uEps ε < H 0 := (hγ _ ht).2 ▸ hglob.2.1 (b0Vchart_neg (ht.2.trans (uEps_neg ha)))
    have hcut := (hB ε he).1
    exact ⟨hleft.trans ht.1,h₂,⟨hglob.2.1.monotone hcut.1,hglob.2.1.monotone hcut.2⟩,hbox _ ht⟩
  have hnorm := bndThmp_background_centre_normalized hn hV₀ ha hab hbg hslope hleft
    (fun ε he => by
      obtain ⟨hcut,hX,hK,hs,htop,hc,_⟩ := hB ε he
      exact ⟨hcut.2,hX,hK,hs,fun V hV => ⟨(htop V hV).1,(htop V hV).2.2,(htop V hV).2.1⟩,
        fun u hu => ⟨(hc u hu).1,(hc u hu).2.2.1,(hc u hu).2.1,(hc u hu).2.2.2⟩⟩)
  have htrace (u : ℝ) (hu : u ∈ Jt) :
      let S := Icc (b0VGamma n u) V₀
      ∀ V ∈ S, let z := derivWithin H J V
        rb (u,H V) = rbg (u,V) ∧ φb (u,H V) = φbg (u,V) ∧
        Ωb (u,H V) = Ωbg (u,V) / z ∧
        partialV Dbg rb (u,H V) * z = partialV D₀ rbg (u,V) := by
    intro S V hV z
    have hVJ : V ∈ J := ⟨(hγ u hu).1.1.trans hV.1,hV.2⟩
    have hG := hH.leftInvOn hVJ
    have hR : rb (u,H V) = rbg (u,V) := by simp only [rb,hG]
    have hP : φb (u,H V) = φbg (u,V) := by simp only [φb,hG]
    have hO : Ωb (u,H V) = Ωbg (u,V) / z := by simp only [Ωb,hG,z]
    have hS : b0VGamma n u < V₀ := (b0Vchart_neg (hu.2.trans (uEps_neg ha))).trans hV₀
    have hm (x : ℝ) (hx : x ∈ S) : (u,x) ∈ D₀ :=
      ⟨hleft.le.trans hu.1.le,hu.2.trans (uEps_neg ha),hx.1,hx.2⟩
    have hmo (x : ℝ) (hx : x ∈ Icc (u) (H V₀)) : (u,x) ∈ Dbg := hbox u hu
      ⟨hleft.le.trans hu.1.le,le_rfl,hx.1,hx.2⟩
    have hmaps (x : ℝ) (hx : x ∈ S) : H x ∈ Icc u (H V₀) :=
      ⟨(hγ u hu).2 ▸ hglob.2.1.monotone hx.1,hglob.2.1.monotone hx.2⟩
    have hz := (hH.hasDerivWithinAt (by norm_num) hVJ).mono
      (Icc_subset_Icc_left (hγ u hu).1.1)
    have hder := (GammaCe.trace_hasDerivWithinAt hmo
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmo _ (hmaps V hV)))).comp V hz hmaps
    change HasDerivWithinAt (fun x => rb (u,H x)) (partialV Dbg rb (u,H V) * z) S V at hder
    have hder' := GammaCe.trace_hasDerivWithinAt hm
      (hbg.2.2.2.1.differentiableOn (by norm_num) _ (hm V hV))
    have hEq := (uniqueDiffOn_Icc hS V hV).eq_deriv _
      (hder.congr (fun x hx => by
        have h := hH.leftInvOn (show x ∈ J from ⟨(hγ u hu).1.1.trans hx.1,hx.2⟩)
        exact (congrArg (fun y => rbg (u,y)) h).symm) hR.symm) hder'
    exact ⟨hR,hP,hO,hEq⟩
  have hcn (u : ℝ) (hu : u ∈ Jt) : rb (u,u) = 0 ∧ Ωb (u,u) = 1 ∧
      partialV Dbg rb (u,u) = 1 / 2 := by
    let v := b0VGamma n u
    have hV := (hγ u hu).1
    have hHv : H v = u := (hγ u hu).2
    obtain ⟨hr,_,hO,hVeq⟩ := hnorm u hu
    obtain ⟨hR,_,hΩ,hs⟩ := htrace u hu v ⟨le_rfl,hV.2⟩
    have hz : derivWithin H J v * deriv (b0VGamma n) u = 1 := by
      have hh := ((hglob.1.differentiable (by simp) v).hasDerivAt.comp u
        (CovRootA.centreChartJacobian hn (hu.2.trans (uEps_neg ha))).2.1)
      have hi : HasDerivAt (fun x : ℝ => x) (deriv H v * deriv (b0VGamma n) u) u :=
        hh.congr_of_eventuallyEq (by
          filter_upwards [gt_mem_nhds (hu.2.trans hν.1)] with x hx
          exact (bnc01_common_centre hn' hν.2 hx.le).symm)
      rw [(hglob.1.differentiable (by simp) v).hasDerivAt.hasDerivWithinAt.derivWithin
        (hH.uniqueDiffOn _ hV)]
      exact hi.unique (hasDerivAt_id u)
    have hzid : derivWithin H J v = 2 * partialV D₀ rbg (u,v) := by
      apply mul_right_cancel₀ (show deriv (b0VGamma n) u ≠ 0 by
        intro h; rw [h,mul_zero] at hz; exact zero_ne_one hz)
      exact hz.trans hVeq.symm
    rw [hHv] at hR hΩ hs
    have hzpos := hH.derivWithin_pos (by norm_num) hV
    refine ⟨hR.trans hr, ?_, ?_⟩
    · rw [hΩ,hO,← hzid,div_self hzpos.ne']
    · apply mul_right_cancel₀ hzpos.ne'
      rw [hs,hzid]
      ring
  refine ⟨Dbg,Ωb,rb,φb,hsol,hspos,hgeom,?_⟩
  have one (ε : ℝ) (he : ε ∈ Ioo εa εb) :
      ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
        let t := uEps ε
        let D := bnc04Domain a t (Y ε)
        IsDoubleNullSolution 3 Λ D Ω' r' φ' ∧
        (∀ p ∈ D, 0 < partialV D r' p) ∧
        (∀ u ∈ Icc a t, r' (u,u) = 0 ∧ Ω' (u,u) = 1 ∧
          partialV D r' (u,u) = 1 / 2 ∧ φ' (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
        (∀ v ∈ Icc t (Y ε), let d := bndTopData Dbg Ωb rb φb ε v
          r' (t,v) = d.1 ∧ Ω' (t,v) = Real.exp d.2.1 ∧ φ' (t,v) = d.2.2) ∧
        ρmax < r' (a,Y ε) ∧
        EqOn (coneDatum a a (Y ε) r' φ') (coneDatum a a (X ε) (r ε) (φ ε)) (Icc 0 ρmax) := by
    let t := uEps ε
    let l := b0VGamma n t
    let I := Icc l (cut ε)
    let I' := Icc t (Y ε)
    have ht := htimes ε he
    obtain ⟨hat,ht0,hY,hpoly⟩ := hgeom ε he
    have htY := ht0.trans_le hY.1
    obtain ⟨hcV,hX,hK,hs,htop,hcen,hmargin⟩ := hB ε he
    have hl : l < cut ε := (b0Vchart_neg (uEps_neg (ha.trans he.1))).trans_le hcV.1
    have hm : MapsTo (fun v => (t,v)) I D₀ :=
      fun _ hv => ⟨hat.le,uEps_neg (ha.trans he.1),hv.1,hv.2.trans hcV.2⟩
    have hm' : MapsTo (fun v => (t,v)) I' Dbg :=
      fun _ hv => hpoly ⟨hat.le,le_rfl,hv.1,hv.2.trans hY.2⟩
    have hp := bndThmp_member_positive hΛ hat hX hK
      (hbg.2.2.2.1.differentiableOn (by norm_num)) hm
      (fun v hv => hslope _ (hm hv)) hs (fun v hv => (htop v hv).1) (by
        rintro ⟨u,v⟩ ⟨hd,hv⟩
        change u = v at hv
        subst v
        exact ⟨(hcen u ⟨hd.1,hd.2.1⟩).1,(hcen u ⟨hd.1,hd.2.1⟩).2.2.1⟩)
    let G' := invFunOn H I
    have hHI : IsIncrDiffeoOn 4 H G' I I' := by
      have h := (bnc01_common_compact_charts hn' hν.2 hl).1
      change IsIncrDiffeoOn 4 H G' I (Icc (H l) (Y ε)) at h
      rwa [(hγ t ht).2] at h
    obtain ⟨hK',_⟩ := bn11_composed_gauge hK hHI
    have hnewtop (v : ℝ) (hv : v ∈ I') :
        let d := bndTopData Dbg Ωb rb φb ε v
        r ε (t,(K ε ∘ G') v) = d.1 ∧
        Ω ε (t,(K ε ∘ G') v) * derivWithin (K ε ∘ G') I' v = Real.exp d.2.1 ∧
        φ ε (t,(K ε ∘ G') v) = d.2.2 := by
      let V := G' v
      have hV := hHI.mapsTo_inv hv
      have hHv : H V = v := hHI.rightInvOn hv
      have hVJ : V ∈ J := ⟨(hγ _ ht).1.1.trans hV.1,hV.2.trans hcV.2⟩
      let z := derivWithin H J V
      have hz : 0 < z := hH.derivWithin_pos (by norm_num) hVJ
      obtain ⟨hR,hP,hO,hV'⟩ := htrace t ht V ⟨hV.1,hV.2.trans hcV.2⟩
      change Ωb (t,H V) = Ωbg (t,V) / z at hO
      change partialV Dbg rb (t,H V) * z = partialV D₀ rbg (t,V) at hV'
      have hzd : derivWithin H I V = z := derivWithin_subset
        (Icc_subset_Icc (hγ t ht).1.1 hcV.2) (hHI.uniqueDiffOn _ hV)
        (hH.contDiffOn.differentiableOn (by norm_num) _ hVJ)
      have hk := ((hK.hasDerivWithinAt (by norm_num) hV).comp v
        (hHI.symm.hasDerivWithinAt (by norm_num) hv) hHI.mapsTo_inv).derivWithin
        (hHI.uniqueDiffOn' _ hv)
      rw [hHI.derivWithin_inv_eq (by norm_num) hv,hzd] at hk
      have hΩpos := hbg.2.2.2.2.2.1 _ (hm hV)
      have hrpos := hslope _ (hm hV)
      rw [hHv] at hR hP hO hV'
      have hd : partialV Dbg rb (t,v) = partialV D₀ rbg (t,V) / z :=
        (eq_div_iff hz.ne').2 hV'
      obtain ⟨hr,ho,hφ⟩ := htop V hV
      simp only [bndTopData] at hr ho hφ ⊢
      change r ε (t,K ε V) = rb (t,v) ∧
        Ω ε (t,K ε V) * derivWithin (K ε ∘ G') I' v = _ ∧
        φ ε (t,K ε V) = (1-ε)*φb (t,v)
      refine ⟨hr.trans hR.symm,?_,hφ.trans (congrArg (fun p => (1-ε)*p) hP).symm⟩
      rw [hk,← mul_assoc,ho,hO,hd,Real.log_div hΩpos.ne' hz.ne',
        Real.log_div hrpos.ne' hz.ne']
      rw [show z⁻¹ = Real.exp (-Real.log z) by rw [Real.exp_neg,Real.exp_log hz],← Real.exp_add]
      congr 1
      dsimp only [D₀,t,V]
      ring
    have hBgreg := hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hm'
    have hBgpos (v : ℝ) (hv : v ∈ I') :
        0 < derivWithin (fun x => rb (t,x)) I' v := by
      rw [(GammaCe.trace_hasDerivWithinAt hm'
        (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hm' hv))).derivWithin
        (uniqueDiffOn_Icc htY v hv)]
      exact hspos _ (hm' hv)
    let b := (uEps εb + t) / 2
    have hbt : b < t := by dsimp [b]; linarith [ht.1]
    have hb₀ : uEps εb < b := by dsimp [b]; linarith [ht.1]
    have hQsub : bnc04Domain b t (Y ε) ⊆ Dbg := fun p hp =>
      hpoly ⟨hleft.le.trans (hb₀.le.trans hp.1),hp.2.1,hp.2.2.1,hp.2.2.2.trans hY.2⟩
    have hQdiff := Cext206.bn17_uniqueDiff hbt htY
    have hsQ := Model2.isDoubleNullSolution_mono hsol hQsub hQdiff
    have hrad := bndThmp_polygon_top_radius_jets hbt htY hsQ (fun u hu => by
      have hu' : u ∈ Jt := ⟨hb₀.trans_le hu.1,hu.2.trans_lt ht.2⟩
      have hmQ : (u,u) ∈ bnc04Domain b t (Y ε) := ⟨hu.1,hu.2,le_rfl,hu.2.trans htY.le⟩
      rw [Model2.partialV_subset hQsub hQdiff hmQ
        (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hQsub hmQ))]
      exact hcn u hu')
    exact bndThmp_transport_to_prescribed_chart hΛ hat hX htY hρ hmargin hK' hs hp hcen
      hnewtop hBgreg hBgpos hrad
  choose Ω' r' φ' h' using one
  exact ⟨fun ε p => if he : ε ∈ Ioo εa εb then Ω' ε he p else 0,
    fun ε p => if he : ε ∈ Ioo εa εb then r' ε he p else 0,
    fun ε p => if he : ε ∈ Ioo εa εb then φ' ε he p else 0,
    fun ε he => by simp only [dite_eq_left he]; exact h' ε he⟩

end CriticalCollapse.Cond
