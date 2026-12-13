module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.StandingMember
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RetainedMember
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RestrictedBackground
public import CriticalCollapse.Proofs.P66ExtA.Definition62BootstrapPointwise
public import CriticalCollapse.Proofs.NonColl.ExteriorComparisonSize
public import CriticalCollapse.Proofs.NonColl.ExteriorNativeConeDatum
public import CriticalCollapse.Proofs.Remainder.BootBackgroundIncoming

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainA B0ChainB BnChainA BnChainB DoubleNull Elem
  FrontierBP GammaCe Geom LocRi191 NCData NonColl P66ExtA Remainder Rrx294

set_option autoImplicit false

/-- The normalized centre of a prescribed mixed chart fixes its terminal
lapse everywhere. This applies also to the member carrying the printed
exterior bounds. -/
theorem COV_NEGFAM_native_terminal {n : ℕ} (hn : 4 ≤ n) {Λ u V₀ ε : ℝ}
    (hΛ : Λ < 0) (hV : 0 < V₀) (he : 0 < ε) (hut : u < uEps ε)
    {Ω r φ : ℝ × ℝ → ℝ} (sol : IsB0Solution n Λ u V₀ Ω r φ)
    (ext : ∀ p ∈ regionExt u V₀, kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤
      partialV (regionExt u V₀) r p ∧ 0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) :
    let t := uEps ε
    let L := b0VGamma n t
    let I := Icc L V₀
    let P := b0P n u V₀
    ∀ {K J O G : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ} {a₀ : ℝ → ℝ}
      (d : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine a₀ Ωd rd φd),
    (∀ v, HasDerivAt K (J v) v ∧ 0 < J v) →
    IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t (K V₀)) →
    (∀ v ∈ I, d.radius (t,K v) = r (t,v) ∧ d.lapse (t,K v)*J v = G v ∧
      d.scalar (t,K v) = (1-ε)*φ (t,v)) →
    (∀ v ∈ Ico L 0, G v = 2*(n:ℝ)*|v|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n v)) →
    O t = 1 →
    ∀ v ∈ I, d.lapse (t,K v)*J v = (2:ℝ)^(ε*(2-ε))*
      (Gt36.bondiGamma P Ω r (t,v))^((1-ε)^2)*partialV P r (t,v) := by
  intro t L I P K J O G Ωd rd φd a₀ d hJ hK hTr hg hO
  have ht := uEps_neg he
  have hL : L < 0 := b0Vchart_neg ht
  have hu : u < 0 := hut.trans ht
  have hm : t ∈ Ico u 0 := ⟨hut.le,ht⟩
  have hi : L ∈ I := ⟨le_rfl,(hL.trans hV).le⟩
  have line (v : ℝ) (hv : v ∈ I) : (t,v) ∈ P := ⟨hut.le,ht,hv⟩
  have gauge := b0GaugeFf_fromSolution_of_inputs hn hΛ ht
    (CovRootA.covRestrictDerived_sol_of_inputs hn hm hV sol)
    (B0Univ.b0Extpos_restrict hV sol ext hm) hV
  have slope (v : ℝ) (hv : v ∈ I) : 0 < partialV P r (t,v) := by
    have h := (gauge.2.1 v hv)
    have hSub : b0P n t V₀ ⊆ P := fun _ hp => ⟨hut.le.trans hp.1,hp.2⟩
    rw [← Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_b0P hn hV)
      (show (t,v) ∈ b0P n t V₀ from ⟨le_rfl,ht,hv⟩)
      (sol.1.2.2.2.1.differentiableOn (by norm_num) _ (line v hv))]
    linarith only [h.1,h.2]
  obtain ⟨_,hCentre⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu hV sol
  let jac := 2*(n:ℝ)*|L|^(2*(n:ℝ)-1)
  have hj : 0 < jac := mul_pos (by positivity [show 0 < n by omega])
    (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
  have hrv := (sol.2.2 t hm).2.2.2
  change partialV P r (t,L)/jac = 1/2 at hrv
  have hω := (hCentre.2 (t,t) ⟨hut.le,le_rfl,ht⟩ rfl).2.2.2.2.1
  change Ω (t,L)/jac = 1 at hω
  have hΓ : Gt36.bondiGamma P Ω r (t,L) = 2 := by
    apply (div_eq_iff (slope L hi).ne').mpr
    linarith only [(div_eq_iff hj.ne').mp hrv,(div_eq_iff hj.ne').mp hω]
  have hcast : ((2*n-1 : ℕ) : ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  apply COV_NEGFAM_terminal_lapse_from_label (label := L) (hL.trans hV) hi sol.1 d.solution
    line (fun v hv => d.contains (Or.inr ⟨rfl,hv⟩)) hK (fun v _ => hJ v) slope
    (fun v hv => (hTr v hv).1) (fun v hv => (hTr v hv).2.2)
  change Gt36.bondiGamma (b0P n u V₀) Ω r (t,L) = 2 at hΓ
  change partialV (b0P n u V₀) r (t,L)/jac = 1/2 at hrv
  have hinv : inverseOutgoingChart n L = t := bnc01_power_inverse (by omega : 1 ≤ n) ht
  rw [(hTr L hi).2.1,hg L ⟨le_rfl,hL⟩,hinv,hO,
    mul_one,hcast,hΓ,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show ε*(2-ε)+(1-ε)^2 = 1 by ring,Real.rpow_one,(div_eq_iff hj.ne').mp hrv]
  dsimp only [jac]
  ring

/-- Use COV-V6 with half the requested loss. Its zero-edge estimates hold
on the entire incoming side of any positive-width comparison rectangle
in the same exterior chart. The width in COV-V6 may be smaller. -/
theorem COV_NEGFAM_exterior_edge (h₆ : Skel.COV_V6) {n : ℕ} (hn : 4 ≤ n)
    {Λ η : ℝ} (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)))
    (CE CI : ℝ) :
    ∃ U > (0:ℝ), ∃ Vstar > (0:ℝ), ∃ CD > (0:ℝ),
    ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar, ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ (kappaLN n (b0c n) Λ) CE CI u V₀ Ω r φ →
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let L := Icc (b0VGamma n t) V₀
    let P := b0P n u V₀
    let a₀ := phiCenterLog ((1-ε)*b0c n)
    ∀ {K J : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
      (d : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine a₀
        (fun p => Real.exp (Gcc258.mixedDatum t a₀ XL p).2.1)
        (fun p => (Gcc258.mixedDatum t a₀ XL p).1) (fun p => (Gcc258.mixedDatum t a₀ XL p).2.2)),
    IsMaximalBackwardDevelopment d →
    IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) →
    (∀ v, HasDerivAt K (J v) v ∧ 0 < J v) →
    EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
    (∀ v ∈ L, d.radius (t,K v) = r (t,v) ∧ d.scalar (t,K v) = (1-ε)*φ (t,v) ∧
      d.lapse (t,K v)*J v = (2:ℝ)^(ε*(2-ε))*(Gt36.bondiGamma P Ω r (t,v))^((1-ε)^2)*
        partialV P r (t,v)) →
    ∀ {W : ℝ} {O R G : ℝ × ℝ → ℝ}, 0 < W → W ≤ V₀ →
    let Q := exteriorRectangle u t W
    IsDoubleNullSolution 3 Λ Q O R G →
    (∀ v ∈ Icc u t, R (v,0) = d.radius (v,K 0) ∧ G (v,0) = d.scalar (v,K 0)) →
    ∀ v ∈ Icc u t,
      |Gt36.bondiGammabar Q R (v,0)-Gt36.bondiGammabar Q r (v,0)| ≤ CD*ε*|v|^(2-η) ∧
      |partialU Q G (v,0)-(1-ε)*partialU Q φ (v,0)| ≤ CD*ε*|v|^(1-b0alpha n-η) := by
  obtain ⟨UD,hUD,A,hA,curve⟩ := COV_NEGFAM_curve_data_domains n hn Λ hΛ
  let B := max 1 (max A CE)
  have hB : 1 ≤ B := le_max_left _ _
  have hη' : η/2 ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)) :=
    ⟨half_pos hη.1,(half_le_self hη.1.le).trans hη.2⟩
  obtain ⟨U,hU,_,V,hV,_,C,hC,cover⟩ := h₆ n hn Λ hΛ (η/2) hη' B hB
  refine ⟨min U UD,lt_min hU hUD,V,hV,2*C,by positivity,?_⟩
  intro u hu V₀ hV₀ Ω r φ bg
  have hb := NegativeCut.enlarge_exterior ((le_max_right A CE).trans (le_max_right 1 _)) bg
  have hdata := Rii283.hasCurveCData_mono ((le_max_left A CE).trans (le_max_right 1 _))
    (curve u ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩ V₀ hV₀.1 Ω r φ bg.1).2
  obtain ⟨paper,center⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV₀.1 bg.1
  have hu' : u ∈ Ico (-(min U U)) 0 := by
    simpa using (show u ∈ Ico (-U) 0 from ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩)
  have hc := cover U V hU hV u hu' V₀ (by simpa using hV₀) Ω r φ bg.1.1 paper center
    hdata hb.2.2.2.2.2.2.2.2
  obtain ⟨_,_,δ,hδ,_,each⟩ := hc.2 u ⟨le_rfl,hu.2⟩
  refine ⟨δ,hδ,?_⟩
  intro ε he t L P a₀ K J XL d hMax hK hJ hInner hTr W O R G hW hWV Q hSol hRay
  let T := bnTildeV n u V₀ Ω r ε
  let Z := invFunOn T (Icc 0 V₀)
  let D := exteriorRectangle u t (T V₀)
  obtain ⟨hut,ht,hT,hSmall,_,hWide,_,_,hE,_,cmp⟩ := each ε he K J XL hK hJ hInner d hMax hTr
  have hz : T 0 = 0 := by simp [T,bnTildeV]
  have hzero : Z 0 = 0 := by
    have hi : Z (T 0) = 0 := hT.leftInvOn ⟨le_rfl,hV₀.1.le⟩
    rwa [hz] at hi
  have rayD (v : ℝ) (hv : v ∈ Icc u t) : (v,0) ∈ D := ⟨hv,le_rfl,by linarith only [hSmall,hWide]⟩
  have rayQ (v : ℝ) (hv : v ∈ Icc u t) : (v,0) ∈ Q := ⟨hv,le_rfl,hW.le⟩
  have hQP : Q ⊆ P := fun p hp =>
    ⟨hp.1.1,hp.1.2.trans_lt ht,(b0Vchart_neg (hp.1.2.trans_lt ht)).le.trans hp.2.1,hp.2.2.trans hWV⟩
  have huQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hut).prod (uniqueDiffOn_Icc hW)
  intro v hv
  have deriv {f g : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f Q) (hg : DifferentiableOn ℝ g D)
      (heq : ∀ x ∈ Icc u t, f (x,0) = g (x,0)) : partialU Q f (v,0) = partialU D g (v,0) := by
    have h₁ := Bnc181.hasDerivWithinAt_slice_u (hf _ (rayQ v hv)) rayQ
    have h₂ := Bnc181.hasDerivWithinAt_slice_u (hg _ (rayD v hv)) rayD
    exact (uniqueDiffOn_Icc hut v hv).eq_deriv _ h₁ (h₂.congr heq (heq v hv))
  have hR := deriv (hSol.2.2.2.1.differentiableOn (by norm_num))
    (hE.2.2.2.1.differentiableOn (by norm_num))
    (fun s hs => by change R (s,0) = d.radius (s,K (Z 0)); rw [hzero]; exact (hRay s hs).1)
  have hG := deriv (hSol.2.2.2.2.1.differentiableOn (by norm_num))
    (hE.2.2.2.2.1.differentiableOn (by norm_num))
    (fun s hs => by change G (s,0) = d.scalar (s,K (Z 0)); rw [hzero]; exact (hRay s hs).2)
  have bgU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f P) :=
    Model2.partialU_subset hQP huQ (rayQ v hv) (hf _ (hQP (rayQ v hv)))
  obtain ⟨_,hr,hφ,_⟩ := cmp (v,0) ⟨hv,le_rfl,hSmall.le⟩
  simp only [zero_mul,add_zero,show 2*(η/2)=η by ring] at hr hφ
  unfold Gt36.bondiGammabar
  rw [hR,hG,bgU (bg.1.1.2.2.2.1.differentiableOn (by norm_num)),
    bgU (bg.1.1.2.2.2.2.1.differentiableOn (by norm_num)),← mul_sub,abs_mul]
  rw [abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),neg_neg]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)]
  · exact hφ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC] : C ≤ 2*C) he.1.le) (by positivity))

end CriticalCollapse.Cond
