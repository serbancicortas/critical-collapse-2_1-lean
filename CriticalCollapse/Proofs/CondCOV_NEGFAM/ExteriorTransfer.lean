module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.ExteriorOriginalCut
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.CommonChart
public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainA BnChainB DoubleNull Elem FrontierBP
  GammaCe Geom LocRi191 NCData NonColl P66ExtA Rrx294

set_option autoImplicit false

/-- Transfer the comparison rectangle to any member with the prescribed
terminal traces. Both the radius and the scalar on the common chart are
identified by mixed uniqueness. -/
theorem COV_NEGFAM_exterior_transfer (h₆ : Skel.COV_V6) {n : ℕ} (hn : 4 ≤ n)
    {Λ η : ℝ} (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4))) (CE CI : ℝ) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U > (0:ℝ), ∃ W > (0:ℝ), ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 W,
    ∀ Ω r φ : ℝ × ℝ → ℝ, IsB0Background n Λ κ CE CI u V₀ Ω r φ →
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let L := b0VGamma n t
    let I := Icc L V₀
    let T := bnTildeV n u V₀ Ω r ε
    let Z := invFunOn T (Icc 0 V₀)
    ∀ s ∈ Ioc (0:ℝ) V₀, s ≤ T V₀ → Z s ∈ Ioo 0 V₀ →
    t < b0vC n Λ t → b0vC n Λ t < 0 →
    ∀ {K J : ℝ → ℝ} {O R G : ℝ × ℝ → ℝ}
      (d : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine
        (phiCenterLog (cEps (b0c n) ε)) O R G),
    d.domain = kM u t (K V₀) →
    IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t (K V₀)) →
    EqOn K (inverseOutgoingChart n) (Icc L (b0VC n Λ t)) →
    (∀ v, HasDerivAt K (J v) v ∧ 0 < J v) →
    (∀ v ∈ I, d.radius (t,K v) = r (t,v) ∧ d.scalar (t,K v) = (1-ε)*φ (t,v)) →
    let RE := fun w => d.radius (u,K (Z w))
    let f := coneDatum u u (K (Z s)) d.radius d.scalar
    let Jε := Icc (d.radius (u,K 0)) (RE s)
    let Jb := Icc 0 (r (u,V₀))
    (∀ w ∈ Icc 0 s, |RE w-r (u,w)| ≤ B*ε*|u|^(q+2-2*η) ∧
      |iteratedDerivWithin 2 f Jε (RE w) -
        (1-ε)*iteratedDerivWithin 2 (initialScalar n u V₀ r φ) Jb (r (u,w))| ≤ M*ε) ∧
    SurjOn RE (Icc 0 s) Jε := by
  intro κ q
  obtain ⟨U,hU,W,hW,cones⟩ := COV_NEGFAM_exterior_original_cut h₆ hn hΛ hη CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro u hu V₀ hV Ω r φ bg
  obtain ⟨δ,hδ,B,hB,M,hM,members⟩ := cones u hu V₀ hV Ω r φ bg
  refine ⟨δ,hδ,B,hB,M,hM,?_⟩
  intro ε he t L I T Z s hs hsT hCut htb hb K J O R G d hDom hK hInner hJ hTop RE f Jε Jb
  obtain ⟨K₀,_,_,d₀,hut,hDom₀,hK₀,hInner₀,_,hTop₀,hCmp⟩ := members ε he
  let w₀ := Z s
  let H := bnc01CommonCoordinate n t
  let D := kM u t (H w₀)
  obtain ⟨Oc,Rc,Gc,sol,pos,axis,slope,trace,_,hRad,hDatum⟩ :=
    COV_NEGFAM_common_chart hn hΛ le_rfl hut htb hb hCut bg hK hInner hJ d hDom hTop
  have hn₁ : 1 ≤ n := by omega
  have ht := htb.trans hb
  have hL : L < 0 := b0Vchart_neg ht
  have hmatch := bn05_prescribed_radial_overlap hn₁ hΛ hut htb hb ht le_rfl
    ⟨hCut.1,hCut.2.le⟩ hK₀ hInner₀ d₀ hTop₀ sol pos axis
    (fun v hv => slope (t,v) ⟨hut.le,le_rfl,hv⟩) trace
  have hLine (v : ℝ) (hv : v ∈ Icc 0 V₀) : (t,v) ∈ regionExt u V₀ := ⟨hut.le,ht,hv⟩
  have sub : regionExt u V₀ ⊆ b0P n u V₀ := fun _ hx =>
    ⟨hx.1,hx.2.1,(b0Vchart_neg hx.2.1).le.trans hx.2.2.1,hx.2.2.2⟩
  obtain ⟨_,tz⟩ := bnc02_tildeV_C4_diffeomorphism (n := n) hV.1 he.1 ⟨hut.le,ht⟩
    (bg.1.1.2.2.1.mono sub) (bg.1.1.2.2.2.1.mono sub)
    (fun v hv => bg.1.1.2.2.2.2.2.1 _ (sub (hLine v hv)))
    (fun v hv => (bg.2.2.1 _ (hLine v hv)).2.trans_le (bg.2.2.1 _ (hLine v hv)).1)
  have z0 : Z 0 = 0 := by simpa only [Z,T,bnTildeV,intervalIntegral.integral_same] using
                                       tz.leftInvOn (show (0:ℝ) ∈ Icc 0 V₀ from ⟨le_rfl,hV.1.le⟩)
  have hInt : Icc 0 s ⊆ Icc 0 (T V₀) := Icc_subset_Icc_right hsT
  have zmem (v : ℝ) (hv : v ∈ Icc 0 s) : Z v ∈ Icc L w₀ :=
    ⟨hL.le.trans (tz.mapsTo_inv (hInt hv)).1,
      tz.symm.strictMonoOn.monotoneOn (hInt hv) (hInt (right_mem_Icc.mpr hs.1.le)) hv.2⟩
  have hMono : StrictMono H := (bnc01_common_smooth hn₁ ht).2.1
  have hLeft : H L = t := bnc01_common_centre hn₁ ht le_rfl
  have hEnd : u < H w₀ := hut.trans (hLeft.ge.trans_lt (hMono (hL.trans hCut.1)))
  have full (v : ℝ) (hv : v ∈ Icc L w₀) : v ∈ I := ⟨hv.1,hv.2.trans hCut.2.le⟩
  let R₀ := outgoingChartField (K₀ ∘ Z) d₀.radius
  let G₀ := outgoingChartField (K₀ ∘ Z) d₀.scalar
  have fields (v : ℝ) (hv : v ∈ Icc 0 s) : Rc (u,H (Z v)) = R₀ (u,v) ∧ Gc (u,H (Z v)) = G₀ (u,v) := by
    have hKV := hK₀.mapsTo (full _ (zmem v hv))
    apply hmatch u ⟨le_rfl,hut.le⟩ (Z v) (zmem v hv)
    rw [hDom₀]
    exact ⟨le_rfl,hut.le,hut.le.trans hKV.1,hKV.2⟩
  have eqR (v : ℝ) (hv : v ∈ Icc 0 s) : R₀ (u,v) = RE v :=
    (fields v hv).1.symm.trans (hRad (Z v) (zmem v hv))
  have r0 : R₀ (u,0) = d.radius (u,K 0) := (eqR 0 (left_mem_Icc.mpr hs.1.le)).trans (by simp [RE,z0])
  have rs := eqR s (right_mem_Icc.mpr hs.1.le)
  have hmap (v : ℝ) (hv : v ∈ Icc 0 s) : H (Z v) ∈ Icc u (H w₀) :=
    ⟨hut.le.trans (hLeft.ge.trans (hMono.monotone (zmem v hv).1)),hMono.monotone (zmem v hv).2⟩
  have cLine (v : ℝ) (hv : v ∈ Icc u (H w₀)) : (u,v) ∈ D := ⟨le_rfl,hut.le,hv⟩
  have rcMono := (incomingConeBondiJetIdentities hEnd sol.2.1 cLine
    (sol.2.2.2.1.of_le (by norm_num)) (sol.2.2.2.2.1.of_le (by norm_num))
    (fun v hv => slope _ (cLine v hv))).1
  have hzmono : StrictMonoOn (H ∘ Z) (Icc 0 s) := fun _ hx _ hy h =>
    hMono (tz.symm.strictMonoOn (hInt hx) (hInt hy) h)
  have hm₀ : StrictMonoOn (fun v => R₀ (u,v)) (Icc 0 s) :=
    (rcMono.comp hzmono hmap).congr (fun v hv => (fields v hv).1)
  have hCont : ContinuousOn (fun v => R₀ (u,v)) (Icc 0 s) := by
    apply ((sol.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) cLine).comp
      ((bnc01_common_smooth hn₁ ht).1.continuous.continuousOn.comp
        (tz.symm.contDiffOn.continuousOn.mono hInt) (mapsTo_univ _ _)) hmap).congr
    exact fun v hv => (fields v hv).1.symm
  have hImage := hCont.image_Icc_of_monotoneOn hs.1.le hm₀.monotoneOn
  change (fun v => R₀ (u,v)) '' Icc 0 s = Icc (R₀ (u,0)) (R₀ (u,s)) at hImage
  have hSurj : SurjOn (fun v => R₀ (u,v)) (Icc 0 s) (Icc (R₀ (u,0)) (R₀ (u,s))) :=
    hImage ▸ surjOn_image (fun v => R₀ (u,v)) (Icc 0 s)
  have eqCommon := (bn05_coneDatum_reparametrize (φ := G₀) (φ' := Gc) hm₀ rcMono hmap fields hSurj).1
  change EqOn _ _ (Icc (R₀ (u,0)) (R₀ (u,s))) at eqCommon
  rw [r0,rs] at eqCommon hSurj
  have hsub : Jε ⊆ Icc 0 (RE s) := by
    apply Icc_subset_Icc_left
    rw [← r0,← (fields 0 (left_mem_Icc.mpr hs.1.le)).1]
    have ha0 := (axis (u,u) ⟨cLine u (left_mem_Icc.mpr hEnd.le),rfl⟩).1
    exact ha0.ge.trans (rcMono.monotoneOn (left_mem_Icc.mpr hEnd.le) (hmap 0 (left_mem_Icc.mpr hs.1.le))
      (hmap 0 (left_mem_Icc.mpr hs.1.le)).1)
  have eqData : EqOn f (coneDatum u 0 s R₀ G₀) Jε := (hDatum.mono hsub).trans eqCommon
  refine ⟨?_,hSurj.congr eqR⟩
  intro w hw
  have hcmp := hCmp s hs hsT w hw
  have hρ : R₀ (u,w) ∈ Jε := by
    change _ ∈ Icc (d.radius (u,K 0)) (RE s)
    rw [← r0,← rs]
    exact ⟨hm₀.monotoneOn (left_mem_Icc.mpr hs.1.le) hw hw.1,
      hm₀.monotoneOn hw (right_mem_Icc.mpr hs.1.le) hw.2⟩
  rw [← eqR w hw,iteratedDerivWithin_congr eqData hρ]
  obtain ⟨hr,hj⟩ := hcmp
  have htwo := hj 2 ⟨by decide,le_rfl⟩
  change |iteratedDerivWithin 2 (coneDatum u 0 s R₀ G₀) (Icc (R₀ (u,0)) (R₀ (u,s))) (R₀ (u,w)) -
    (1-ε)*iteratedDerivWithin 2 (initialScalar n u V₀ r φ) Jb (r (u,w))| ≤ M*ε at htwo
  rw [r0,rs] at htwo
  exact ⟨hr,htwo⟩

end CriticalCollapse.Cond
