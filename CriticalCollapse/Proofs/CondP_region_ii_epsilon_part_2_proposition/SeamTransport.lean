module

public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.Prio10.StandingFirstStripBackground
import CriticalCollapse.Proofs.Cext206.MixedGeometry
import CriticalCollapse.Proofs.MiscBGB.SourceSeam
import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
import CriticalCollapse.Proofs.Prio4.FirstStripAmbientBackgroundCurve
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem RiEps NCData MiscBGB RrChainA DoubleNull LocRi191 Ri211

set_option autoImplicit false

-- Restrict the two incoming derivatives in the RR-63-D bounds to the
-- matching curve, using the prescribed Region I uniqueness theorem.
private theorem pairedIncomingDifference {I D E : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {s : ℝ} (hI : UniqueDiffOn ℝ I) (hiD : I ⊆ D) (hiE : I ⊆ E)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    {p : ℝ × ℝ} (hp : p ∈ I) :
    partialU I (fun q => f q - s*g q) p = partialU D f p - s*partialU E g p := by
  have hf' := hf p (hiD hp)
  have hg' := hg p (hiE hp)
  rw [partialU_sub (hI p hp) (hf'.mono hiD) ((hg'.mono hiE).const_mul s),
    GT03.partialU_const_mul s (hI p hp) (hg'.mono hiE),
    Model2.partialU_subset hiD hI hp hf', Model2.partialU_subset hiE hI hp hg']

private theorem matchingIncoming {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let δ := 1 + alphaC c / (2*c^2) - alphaC c
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let I := regionIEps uIn t c Λ ε
      ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      I ⊆ D → IsDoubleNullSolution 3 Λ D Ωe re φe →
      HasCenterData D (phiCenterLog (cEps c ε)) Ωe re φe →
      (∀ v, (t,v) ∈ I → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurveEps c Λ ε u)
        |partialU D re p - partialU (b0D uIn) r p| ≤ C*ε*r p*|u| ∧
        |partialU D φe p - (1-ε)*partialU (b0D uIn) φ p| ≤ C*ε*|u|^(δ-4*θ) := by
  intro c θ δ
  obtain ⟨UD,hUD,eD,heD,C,hC,HD⟩ := FrontierRR.rr63D_constructedSourceContract hn hΛ hη
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UD (min UG (bgSourceCutoff hn hΛ))
  let eΛ := 1/(16*(1+|Real.log |Λ| / Real.log 4|))
  let e := min eD (min (1/16) eΛ)
  have huG : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have he16 : e ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨U,lt_min hUD (lt_min hUG.1 (bgSourceCutoff_pos hn hΛ)),
    e,lt_min heD (lt_min (by norm_num) (by dsimp [eΛ]; positivity)),C,hC,?_⟩
  intro uIn hu Ω r φ hBg hBC ε he t I D Ωe re φe hiD hs hCe hT
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {a : ℝ} (h : e ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hut,hWidth,_⟩ := HG c hc uIn (cone huG) ε (cut he16)
  obtain ⟨Z,hZ,hZE,_,hZR,hZφ,_,hCZ,_,_,_,hRows⟩ :=
    HD c hc uIn (cone (min_le_left _ _)) ε (cut (min_le_left _ _))
  change Z.domainEps = I at hZE
  obtain ⟨ha,hb⟩ := rrP_sourceParameterBounds hn hc
  have hiZ : I ⊆ Z.domain := by
    rw [hZ]
    apply rrP_enlargedRegionInclusion hΛ ha hb he.1
      ((cut he16).2.trans_le (min_le_left _ _)).le
    · exact (neg_le_neg (huG.trans (hUG.2.trans (by norm_num)))).trans hu.1
    · exact (he.2.trans_le (min_le_left _ _)).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))
  have hiB : I ⊆ b0D uIn := by
    intro p hp
    have hz := hZ ▸ hiZ hp
    exact ⟨hp.1,hp.2.2.1,hz.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos (div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))⟩
  have hBG := BnChainA.bnasm_regionI_background_agreement hn hΛ
    (cone ((min_le_right _ _).trans (min_le_right _ _))) hBg hBC
  have hrZ : EqOn Z.radius r I :=
    fun p hp => (hZR (hiZ hp)).trans (hBG p (hiB hp)).2.1.symm
  have hφZ : EqOn Z.phi φ I := by
    intro p hp
    rw [hZφ (hiZ hp)]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul] using
      (hBG p (hiB hp)).2.2.symm
  have hZSol := hZE ▸ Z.solutionEps
  have hIC := hasCenterData_restrict (gtContU_solution_two hs) hCe hiD hZSol.2.1
  have hCone v (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      re (t,v) = Z.radiusEps (t,v) ∧ φe (t,v) = Z.phiEps (t,v) := by
    have hp : (t,v) ∈ I := ⟨hut.le,le_rfl,hv⟩
    rw [Z.radius_data v hv,Z.scalar_data v hv,hrZ hp,hφZ hp]
    exact hT v hp
  have hZCentre : HasCenterData I (phiCenterLog (cEps c ε)) Z.OmegaEpsSq Z.radiusEps Z.phiEps := hZE ▸ hCZ
  have hZpos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) : 0 < partialV I Z.radiusEps (t,v) := by
    rw [← hZE,Z.dRadius_eq hv]
    exact Z.dRadius_pos v hv
  have hEq := r63b4_prescribedRegionI_eq hΛ (uEps_neg he.1) hut.le Z.hab
    (Model2.isDoubleNullSolution_mono hs hiD hZSol.2.1) hZSol hIC hZCentre
    (fun v hv => (hCone v hv).1) (fun v hv => (hCone v hv).2)
    hZpos
  have hr : EqOn (radiusDifference Z.radius Z.radiusEps) (fun q => re q-r q) I :=
    fun q hq => by simp only [radiusDifference,hrZ hq,(hEq q hq).2.1]
  have hφ : EqOn (scalarDifference Z.phi Z.phiEps ε) (fun q => φe q-(1-ε)*φ q) I :=
    fun q hq => by simp only [scalarDifference,hφZ hq,(hEq q hq).2.2]
  intro u hu' p
  have hp : p ∈ I := ⟨hu'.1,hu'.2,(hWidth u hu').le,le_rfl⟩
  obtain ⟨_,_,_,hrU,_,_,hφU,_⟩ := hRows p (hZE.symm ▸ hp)
  rw [hZE] at hrU hφU
  have hr' := pairedIncomingDifference (s := 1) hZSol.2.1 hiD hiB
    (hs.2.2.2.1.differentiableOn (by norm_num)) (hBg.2.2.2.1.differentiableOn (by norm_num)) hp
  simp only [one_mul] at hr'
  have hφ' := pairedIncomingDifference (s := 1-ε) hZSol.2.1 hiD hiB
    (hs.2.2.2.2.1.differentiableOn (by norm_num)) (hBg.2.2.2.2.1.differentiableOn (by norm_num)) hp
  rw [partialU_congr hr hp,hr',hrZ hp] at hrU
  rw [partialU_congr hφ hp,hφ'] at hφU
  exact ⟨hrU,hφU⟩


open Gt36 BdBondi Geom Rrx294 RrChainC

/-- The right side of the scalar wave equation in the native chart, on a
radial segment strictly above the centre (arXiv v1 L.2668 and L.2732). -/
noncomputable def seamWaveSource (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) / (2 * r p)

private theorem incomingChanges {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ} {Λ u a b : ℝ}
    (h : IsDoubleNullSolution 3 Λ D O r φ) (hab : a ≤ b)
    (seg : ∀ v ∈ Icc a b, (u,v) ∈ D ∩ closure (interior D) ∧ r (u,v) ≠ 0) :
    bondiGammabar D r (u,b) - bondiGammabar D r (u,a) =
      (∫ v in a..b, -Λ * O (u,v) * r (u,v)) ∧
    partialU D φ (u,b) - partialU D φ (u,a) =
      (∫ v in a..b, seamWaveSource D r φ (u,v)) := by
  have seg' z (hz : z ∈ uIcc a b) := seg z (uIcc_of_le hab ▸ hz)
  have bar : ContDiffOn ℝ 1 (bondiGammabar D r) D :=
    contDiffOn_const.mul ((Calc.contDiffOn_partialU h.2.1 h.2.2.2.1).of_le (by norm_num))
  have nu : ContDiffOn ℝ 1 (partialU D φ) D :=
    Calc.contDiffOn_partialU h.2.1 (h.2.2.2.2.1.of_le (by norm_num))
  constructor
  · rw [← Energy2.integral_partialV_segment h.2.1 bar (fun z hz => (seg' z hz).1.1)]
    exact intervalIntegral.integral_congr fun z hz =>
      bdBondi_gammabar_w h (seg' z hz).1.1 (seg' z hz).1.2
  · rw [← Energy2.integral_partialV_segment h.2.1 nu (fun z hz => (seg' z hz).1.1)]
    exact intervalIntegral.integral_congr fun z hz =>
      bdBondi_nullPhi_w h (seg' z hz).1.1 (seg' z hz).1.2 (seg' z hz).2

/-- On every outgoing segment from the matching curve to a point of the first strip,
the signed integrals of the radius and scalar sources recover the changes in the
barred lapse and incoming scalar differences. The remaining matching errors have the
weights required by the strip and zero-edge interfaces. -/
theorem regionIIEpsilonPart2_seamTransport {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb φb,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ob rb φb →
    let D := b0D uIn
    let O := paperLapse n Ob
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    HasCenterData D (phiCenterLog c) O r φ →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
    let t := uEps ε
    let s := epsilonSeam c Λ ε
    let Q := kM uIn t s
    ∀ Oe re φe, IsDoubleNullSolution 3 Λ Q Oe re φe →
    HasCenterData Q (phiCenterLog (cEps c ε)) Oe re φe →
    (∀ v ∈ Icc t s, re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
    ∀ u ∈ Icc uIn t,
      let a := vCurveEps c Λ ε u
      ∀ w ∈ Icc a s,
      let G := (∫ v in a..w, -Λ * Oe (u,v) * re (u,v)) -
        (∫ v in a..w, -Λ * O (u,v) * r (u,v))
      let N := (∫ v in a..w, seamWaveSource Q re φe (u,v)) -
        (1-ε)*(∫ v in a..w, seamWaveSource D r φ (u,v))
      |bondiGammabar Q re (u,w) - bondiGammabar D r (u,w) - G| ≤ C*ε*|u|^(2-η) ∧
      |partialU Q φe (u,w) - (1-ε)*partialU D φ (u,w) - N| ≤ C*ε*|u|^(1-alphaC c-η) := by
  intro c
  obtain ⟨UM,hUM,eM,heM,C,hC,matchData⟩ := matchingIncoming hn hΛ hη
  obtain ⟨UB,hUB,_,eB,heB,he16,B,hB,bg⟩ := Prio10.bd_firstStrip_standing_background hn hΛ
  obtain ⟨UG,hUG,geo⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UM (min UB UG)
  let e := min eM (min eB (1/16))
  refine ⟨U,lt_min hUM (lt_min hUB hUG.1),e,lt_min heM (lt_min heB (by norm_num)),2*C,by positivity,?_⟩
  intro uIn hu V₀ hV Ob rb φb hBg D O r φ hBC ε he t s Q Oe re φe hSol hCe hTrace u hi a w hw G N
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {z : ℝ} (h : e ≤ z) : ε ∈ Ioo 0 (min z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have h16 := cut (z := 1/16) (by simp [e,min_le_iff])
  have hε16 := h16.2.trans_le (min_le_left _ _)
  have huG := cone (Z := UG) (by simp [U,min_le_iff])
  obtain ⟨hut,wider,_⟩ := geo c (b0c_sq_eq n hn) uIn huG ε h16
  have ht := uEps_neg he.1
  have hce : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  have hsn : s < 0 := vCurveEps_neg c Λ ε t hΛ hce ht
  have hts : t < s := wider t ⟨hut.le,le_rfl⟩
  have hu0 := hi.2.trans_lt ht
  have hmono := MiscBGB.epsilon_curve_monotone hΛ hce hu0 ht hi.2
  have has : a ≤ s := hmono
  have hua : u < a := wider u hi
  have hQD : Q ⊆ D := fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hsn⟩
  have hIQ : regionIEps uIn t c Λ ε ⊆ Q := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans
      (MiscBGB.epsilon_curve_monotone hΛ hce (hp.2.1.trans_lt ht) ht hp.2.1)⟩
  have hPaper : IsDoubleNullSolution 3 Λ D O r φ := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV hBg).1
  obtain ⟨hr,hφ⟩ := matchData uIn (cone (min_le_left _ _)) O r φ hPaper hBC ε
    (cut (min_le_left _ _)) Q Oe re φe hIQ hSol hCe (fun v hv => hTrace v hv.2.2) u hi
  have hBcut := cut (z := eB) (by simp [e,min_le_iff])
  have hp : toUV n (u,a) ∈ firstStripCommonDomain n c Λ ε uIn :=
    ⟨(u,a),⟨hi,le_rfl,has⟩,rfl⟩
  have hrmax : r (u,a) ≤ |u| := ((bg uIn (cone (by simp [U,min_le_iff])) V₀ hV hBg hBC ε
    he.1 (hBcut.2.le.trans (min_le_left _ _)) (he.2.trans_le (min_le_right _ _))).1 _ hp).2.1
  have hcl := Cext206.bn17_mem_closure_interior hut hts
  have seg v (hv : v ∈ Icc a s) : (u,v) ∈ Q := ⟨hi.1,hi.2,hua.le.trans hv.1,hv.2⟩
  have hoff v (hv : v ∈ Icc a s) : (u,v) ∉ centerLine := (hua.trans_le hv.1).ne
  obtain ⟨eg,en⟩ := incomingChanges hSol hw.1 (fun v hv₀ => by
    have hv : v ∈ Icc a s := ⟨hv₀.1,hv₀.2.trans hw.2⟩
    exact ⟨⟨seg v hv,hcl (seg v hv)⟩,
    fun hz => hoff v hv ((hCe.1 _ (seg v hv)).2.mp hz)⟩)
  obtain ⟨bg',bn⟩ := incomingChanges hPaper hw.1 (fun v hv₀ => by
    have hv : v ∈ Icc a s := ⟨hv₀.1,hv₀.2.trans hw.2⟩
    exact ⟨⟨hQD (seg v hv),
    closure_mono (interior_mono hQD) (hcl (seg v hv))⟩,fun hz => hoff v hv ((hBC.1 _ (hQD (seg v hv))).2.mp hz)⟩)
  have hx := abs_pos.mpr hu0.ne
  have hε : 0 < ε := he.1
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [hi.1,huG.1,hUG.2]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show 2-η ≤ (2:ℝ) by linarith only [hη.1])
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have htiny : 4*(η/(40*(n:ℝ))) ≤ η := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hη.1,mul_nonneg hη.1.le (sub_nonneg.mpr hnR)]
  have hα : 0 ≤ alphaC c / (2*c^2) := by unfold alphaC; positivity
  have hδ := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show 1-alphaC c-η ≤ 1+alphaC c/(2*c^2)-alphaC c-4*(η/(40*(n:ℝ))) by linarith only [htiny,hα])
  constructor
  · dsimp only [G]
    rw [← eg,← bg',show bondiGammabar Q re (u,w) - bondiGammabar D r (u,w) -
      ((bondiGammabar Q re (u,w)-bondiGammabar Q re (u,a)) -
       (bondiGammabar D r (u,w)-bondiGammabar D r (u,a))) =
      -2*(partialU Q re (u,a)-partialU D r (u,a)) by unfold bondiGammabar; ring,
      abs_mul,abs_neg,abs_of_pos two_pos]
    calc
      _ ≤ 2*(C*ε*r (u,a)*|u|) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ ≤ 2*C*ε*|u|^(2:ℝ) := by
        rw [Real.rpow_two, pow_two]
        calc
          _ ≤ 2*(C*ε*|u| * |u|) := by gcongr
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · dsimp only [N]
    rw [← en,← bn]
    calc
      _ = |partialU Q φe (u,a) - (1-ε)*partialU D φ (u,a)| := by congr 1; ring
      _ ≤ _ := hφ.trans <| mul_le_mul (show C*ε ≤ 2*C*ε by nlinarith only [mul_nonneg hC.le he.1.le])
        hδ (Real.rpow_nonneg (abs_nonneg u) _) (by positivity)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_seamTransport
