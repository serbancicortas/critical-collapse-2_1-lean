module

public import CriticalCollapse.Proofs.Ria279.OwnerSeven
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.FrontierNC.CharacteristicData
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentInterior
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.B0in286.B0In31
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction

public import CriticalCollapse.Proofs.FrontierRIE.InteriorRadius
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentExterior
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section
namespace CriticalCollapse.FrontierORPH

open Set B0 B0x287 Elem
open scoped ContDiff

/-- Exterior incoming-radius estimate on the prescribed outgoing cone.
The derivative uses the area-gauge incoming coordinate, whose slope in the
centre-normalized coordinate is one at the cone. The Region II and exterior
size rows use the same background fields as the cone traces. The size
coefficient fixes the width cutoff, and the error coefficient precedes it. -/
theorem duREpsilonExterior (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0,
    ∀ K > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    (∀ p ∈ regionExt uIn V0,
      kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2)) →
    (∀ p ∈ toUV n '' B0.regionII n Λ uIn,
      |r p| ≤ K*|p.1| ∧ Ω p ≤ K*|p.1|^(b0c n^2)) →
    (∀ p ∈ regionExt uIn V0,
      |r p| ≤ K*|p.1| ∧ Ω p ≤ K*|p.1|^(b0c n^2)) →
    ∃ epsCap > 0, ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let VC := b0VC n Λ a
      let J := Icc (b0VGamma n a) V0
      let rV := partialV (b0P n uIn V0) r
      let γ := fun V => Ω (a,V) / rV (a,V)
      ∃ R ψ : ℝ → ℝ,
        ContDiffOn ℝ 4 R J ∧
        (∀ V ∈ J, 0 < derivWithin R J V) ∧ R (b0VGamma n a) = 0 ∧
        EqOn R (fun V => r (a,V)) J ∧
        0 < R V0 ∧ ContDiffOn ℝ 3 ψ (Icc 0 (R V0)) ∧
        (∀ V ∈ J, ψ (R V) = (1-eps)*φ (a,V)) ∧
        ∀ (D : Set (ℝ × ℝ)) (OE rE φE : ℝ × ℝ → ℝ),
          IsDevelopment 2 Λ (R V0) ψ D OE rE φE →
          ∀ V ∈ Icc VC V0, ∃ eI eE : ℝ,
            partialU D rE (0,2*r (a,V)) = -1/2 +
              (∫ t in VC..V, Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*
                r (a,t)*rV (a,t)) + eI ∧
            |eI| ≤ C*|a|^2 ∧
            partialU D rE (0,2*r (a,V)) = -1/2 + eE ∧
            |eE| ≤ C*|a|^(b0c n^2+1) := by
  let c := b0c n
  have hc := b0c_sq_eq n hn
  have hcpos := b0Par_c_pos n hn
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  obtain ⟨UR,hUR,_,_,HR⟩ := Ria279.mainPropositionRegionI Λ hΛ c (by linarith only [hc₀]) hc₁
  obtain ⟨UI,hUI,_,_,HI⟩ :=
    EpsChainA.futureNonCollapsingProposition_duREpsilonInterior_development n hn Λ hΛ
  obtain ⟨CI,hCI,UL,hUL,VL,hVL,HL⟩ := FrontierRIE.duREpsilonInterior n hn Λ hΛ
  obtain ⟨UG,hUG,_,HG⟩ := EpsChainA.nonCollapsingData_canonicalCone n hn Λ hΛ
  let U := min UR (min UI (min UL UG))
  let C := CI + |Λ|
  refine ⟨C,add_pos_of_pos_of_nonneg hCI (abs_nonneg _),U,
    lt_min hUR (lt_min hUI (lt_min hUL hUG)),?_⟩
  intro K hK
  -- Absorb the source size coefficient by restricting the integration width.
  let w := 1 / (2*(K^2+1))
  have hw : 0 < w := by dsimp [w]; positivity
  let Vstar := min VL (min 1 w)
  refine ⟨Vstar,lt_min hVL (lt_min one_pos hw),?_⟩
  intro uIn hu V0 hV Ω r φ hB hE hII hExt
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ioo (-T) 0 :=
    ⟨(neg_le_neg h).trans_lt hu.1,hu.2⟩
  obtain ⟨eL,heL,interior⟩ := HL uIn (liftU (by simp [U,min_le_iff])) V0
    ⟨hV.1,hV.2.trans (min_le_left _ _)⟩
  let uG := max uIn (b0vOfV n (-w))
  have huG : uG ∈ Ioo (-UG) 0 :=
    ⟨(liftU (by simp [U,min_le_iff])).1.trans_le (le_max_left _ _),
      max_lt hu.2 (b0vOfV_neg (neg_neg_of_pos hw))⟩
  obtain ⟨eG,heG,geometry⟩ := HG uG huG V0
    ⟨hV.1,hV.2.trans (by simp [Vstar,min_le_iff])⟩
  let e := min eL (min eG 1)
  refine ⟨e,lt_min heL (lt_min heG one_pos),?_⟩
  intro eps he a VC J rV γ
  have heL' : eps ∈ Ioo 0 eL := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heG' : eps ∈ Ioo 0 eG := ⟨he.1,he.2.trans_le (by simp [e,min_le_iff])⟩
  have he1 : eps ∈ Icc (0 : ℝ) 1 := ⟨he.1.le,he.2.le.trans (by simp [e,min_le_iff])⟩
  obtain ⟨haG,ha,ha1,_,hab,hb,hLVC,hVC,_,_⟩ := geometry eps heG'
  have haIn : uIn < a := (le_max_left _ _).trans_lt haG
  obtain ⟨R,ψ,hR,hRp,hR0,hEqR,hTop,hψ,hψTrace,_,hInterior⟩ :=
    interior Ω r φ hB hE eps heL'
  refine ⟨R,ψ,hR,hRp,hR0,hEqR,hTop,hψ,hψTrace,?_⟩
  intro D OE rE φE hDev
  let b := b0vC n Λ a
  let RI := CriticalCollapse.regionI c Λ uIn
  let rI := fun p => r (toUV n p)
  let L := b0VGamma n a
  have hn1 : 1 ≤ n := by omega
  have hLR : L < V0 := (hLVC.trans hVC).trans hV.1
  let φI := fun p => φ (toUV n p)
  let OI := paperLapse n Ω
  obtain ⟨hPaper,hDV,hMass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV.1 hB.1
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hB
  have hPaper₂ := GtMisc.gt19_solution_two hPaper
  have hCentre : HasCenterData (b0D uIn) (phiCenterLog c) OI rI φI :=
    Prio9.bn06_backgroundCentreData hPaper₂
      (fun t ht => (hB.2.2 t ht).1)
      (fun t ht => (hDV (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.2.2)
      (fun t ht => (hMass (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.1)
      (fun t ht => (hB.2.2 t ht).2.2.1)
      (fun p hp => (hMono p hp).2.2)
  have hIeq := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : RI ⊆ b0D uIn := by
    intro p hp
    change p ∈ CriticalCollapse.regionI (b0c n) Λ uIn at hp
    rw [← hIeq] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  obtain ⟨_W,_Q,_P,hReference,_,_,_⟩ :=
    HR uIn ⟨(liftU (by simp [U,min_le_iff])).1.le,hu.2⟩
  have hUnique : UniqueDiffOn ℝ RI := (hReference 2 le_rfl).2.1
  have hSolI := Model2.isDoubleNullSolution_mono hPaper₂ hSub hUnique
  have hCentreI := RiiOwnerB.centerData_restrict hPaper₂ hUnique hSub hCentre
  have hSeg (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ RI := by
    change (a,v) ∈ CriticalCollapse.regionI (b0c n) Λ uIn
    rw [← hIeq]
    exact ⟨haIn.le,ha,hv.1,hv.2⟩
  have hRpos (v : ℝ) (hv : v ∈ Icc a b) : 0 < partialV RI rI (a,v) := by
    rw [Model2.partialV_subset hSub hUnique (hSeg v hv)
      (hPaper₂.2.2.2.1.differentiableOn (by norm_num) _ (hSub (hSeg v hv)))]
    exact (by norm_num : (0:ℝ) < 1/2).trans_le (hMono (a,v) (hSub (hSeg v hv))).2.1
  have hLabel (v : ℝ) (hv : v ∈ Icc a b) : b0Vchart n v ∈ J :=
    ⟨(b0Vchart_le_iff hn1 ha (hv.2.trans_lt hb)).2 hv.1,
      (b0Vchart_neg (hv.2.trans_lt hb)).le.trans hV.1.le⟩
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn hRp
  have hData (v : ℝ) (hv : v ∈ Icc a b) :
      rI (a,v) ∈ Icc 0 (R V0) ∧ ψ (rI (a,v)) = (1-eps)*φI (a,v) := by
    have ht := hLabel v hv
    have hh := hEqR ht
    change R (b0Vchart n v) = rI (a,v) at hh
    rw [← hh]
    exact ⟨⟨hR0 ▸ hm.monotoneOn (left_mem_Icc.mpr hLR.le) ht ht.1,
      hm.monotoneOn ht (right_mem_Icc.mpr hLR.le) ht.2⟩,
      hψTrace _ ht⟩
  obtain ⟨_,_,hRadius⟩ := HI c hcpos hc
    uIn ⟨(liftU (by simp [U,min_le_iff])).1.le,hu.2⟩
    OI rI φI hSolI hCentreI eps he1 a b hab hSeg hRpos (R V0) ψ hData
    D OE rE φE hDev
  have hAreaInterior (v : ℝ) (hv : v ∈ Icc a b) :
      partialU D rE (0,2*rI (a,v)) = -1/2 +
        (∫ t in a..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (OI (a,t)/partialV RI rI (a,t))^((1-eps)^2)*
            rI (a,t)*partialV RI rI (a,t)) ∧
      |partialU D rE (0,2*rI (a,v))+1/2| ≤ CI*|a|^2 := by
    have hEq := (hRadius v hv).2.1
    have hBound := (hInterior D OE rE φE hDev v hv).2
    rw [(hRadius v hv).1] at hEq hBound
    exact ⟨hEq,hBound⟩
  have hCone : ∀ V ∈ J, (a,V) ∈ b0P n uIn V0 :=
    fun V hVj => ⟨haIn.le,ha,hVj.1,hVj.2⟩
  have hRange (V : ℝ) (hVj : V ∈ J) : r (a,V) ∈ Icc 0 (R V0) := by
    have hr : R V = r (a,V) := hEqR hVj
    rw [← hr]
    exact ⟨hR0 ▸ hm.monotoneOn (left_mem_Icc.mpr hLR.le) hVj hVj.1,
      hm.monotoneOn hVj (right_mem_Icc.mpr hLR.le) hVj.2⟩
  have hTrace (V : ℝ) (hVj : V ∈ J) : ψ (r (a,V)) = (1-eps)*φ (a,V) := by
    have hr : R V = r (a,V) := hEqR hVj
    rw [← hr]
    exact hψTrace V hVj
  have hPos (V : ℝ) (hVj : V ∈ J) : 0 < rV (a,V) := by
    have hd := GammaCe.trace_hasDerivWithinAt hCone
      (hB.1.2.2.2.1.differentiableOn (by norm_num) _ (hCone V hVj))
    change 0 < partialV (b0P n uIn V0) r (a,V)
    have heq := derivWithin_congr hEqR (hEqR hVj)
    rw [← hd.derivWithin (uniqueDiffOn_Icc hLR V hVj), ← heq]
    exact hRp V hVj
  have hVertex : Ω (a,L) / rV (a,L) = 2 := by
    have hp : (a,a) ∈ b0D uIn := ⟨haIn.le,le_rfl,ha⟩
    have hN := hCentre.2 (a,a) hp rfl
    have ho := hN.2.2.2.2.1
    have hr := hN.1
    rw [hDV _ hp] at hr
    change Ω (a,L)/(2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) = 1 at ho
    change rV (a,L)/(2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) = 1/2 at hr
    have hj : 0 < 2*(n:ℝ)*|L|^(2*(n:ℝ)-1) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hL : L < 0 := b0Vchart_neg ha
      exact mul_pos (mul_pos (by norm_num) hnR) (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
    have hrv := hPos L (left_mem_Icc.mpr hLR.le)
    apply (div_eq_iff hrv.ne').2
    have hv := (div_eq_iff hj.ne').1 hr
    have hLapse := (div_eq_iff hj.ne').1 ho
    linarith only [hLapse,hv]
  have hSizes (V : ℝ) (hV' : V ∈ Icc VC V0) :
      |r (a,V)| ≤ K*|a| ∧ Ω (a,V) ≤ K*|a|^(c^2) := by
    by_cases hv : V < 0
    · exact hII _ (EpsChainA.negativeCone_mem_regionII hn1 hΛ ⟨haIn.le,ha⟩ ⟨hV'.1,hv⟩)
    · exact hExt _ ⟨haIn.le,ha,le_of_not_gt hv,hV'.2⟩
  have hL : -w ≤ L := by
    change -w ≤ b0Vchart n a
    rw [← b0Vchart_b0vOfV hn1 (neg_neg_of_pos hw)]
    exact (b0Vchart_le_iff hn1 (b0vOfV_neg (neg_neg_of_pos hw)) ha).mpr
      ((le_max_right _ _).trans haG.le)
  have hWidth : V0-VC ≤ 2*w := by
    have hVw : V0 ≤ w := hV.2.trans (by simp [Vstar,min_le_iff])
    linarith only [hVw,hL.trans hLVC.le]
  have hCoeff : CI + |Λ| * K^2 * (2*w) ≤ C := by
    have hScale : K^2*(2*w) ≤ 1 := by
      have hd : 0 < K^2+1 := by positivity
      calc
        _ = K^2/(K^2+1) := by dsimp only [w]; field_simp [hd.ne']
        _ ≤ 1 := (div_le_one hd).2 (by linarith)
    calc
      _ = CI + |Λ| * (K^2*(2*w)) := by ring
      _ ≤ C := by
        exact add_le_add le_rfl (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hScale (abs_nonneg Λ))
  have hq : c^2 ≤ 1 := by linarith only [hc₁]
  have hRadiusMatch : r (a,VC) = rI (a,b) := rfl
  have hResult := (EpsChainA.futureNonCollapsingProposition_exterior_development_of_backgroundSizes
    (width := 2*w) (K := K) (CI := CI) (q := c^2) ha ha1.le hq hK.le he1 hLVC.le
    (hVC.le.trans hV.1.le) hLR hWidth hab.le
    (GtMisc.gt19_solution_two hB.1) hDev hCone hRange hTrace hPos hVertex
    (hB.2.2 a ⟨haIn.le,ha⟩).1 hRadiusMatch hAreaInterior hSizes).1
  intro V hV'
  obtain ⟨eI,eE,hIntegral,hI,hExpansion,hE⟩ := hResult V hV'
  exact ⟨eI,eE,hIntegral,hI.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg Λ)) (sq_nonneg _)),
    hExpansion,hE.trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))⟩

end CriticalCollapse.FrontierORPH
