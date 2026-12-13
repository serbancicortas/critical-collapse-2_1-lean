module

public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract
public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry
public import CriticalCollapse.Proofs.GarfR.Bounds

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe RiEps Ri211 GarfExact

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.1): the background
first, second outgoing and mixed third jets restrict to the actual closed
epsilon domain. Unique within-domain derivatives suffice at every edge. -/
theorem rr63Dc2_restrictedScalarJets {D Q : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hsub : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ 3 f D) :
    ∀ p ∈ Q,
      partialU Q f p = partialU D f p ∧
      partialV Q f p = partialV D f p ∧
      partialV Q (partialV Q f) p = partialV D (partialV D f) p ∧
      partialU Q (partialV Q (partialV Q f)) p =
        partialU D (partialV D (partialV D f)) p := by
  have hv : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hvv : ContDiffOn ℝ 1 (partialV D (partialV D f)) D :=
    contDiffOn_partialV hv hD
  have eV : EqOn (partialV Q f) (partialV D f) Q := fun p hp =>
    Model2.partialV_subset hsub hQ hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have eVV : EqOn (partialV Q (partialV Q f)) (partialV D (partialV D f)) Q := by
    intro p hp
    rw [partialV_congr eV hp]
    exact Model2.partialV_subset hsub hQ hp
      (hv.differentiableOn (by norm_num) p (hsub hp))
  intro p hp
  refine ⟨Model2.partialU_subset hsub hQ hp
    (hf.differentiableOn (by norm_num) p (hsub hp)),eV hp,eVV hp,?_⟩
  rw [partialU_congr eVV hp]
  exact Model2.partialU_subset hsub hQ hp
    (hvv.differentiableOn (by norm_num) p (hsub hp))

/-- Graph node RR-63-DC2 (RR-63D-C2, section 3.1, b3--b4):
the full scalar second and mixed third background jets follow from the
landed compact-parameter Region I estimates and the explicit Garfinkle
bounds. The coefficient and cone cutoff are fixed before the background
parameter, cone and fields. No derivative majorant is an assumption. -/
theorem rr63Dc2_backgroundScalarJets {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B ≥ 1, ∃ U > 0, U ≤ 1 ∧
    ∀ c uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn < 0 → |uIn| ≤ U →
    ∀ O r phi : ℝ × ℝ → ℝ,
    let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
    IsDoubleNullSolution 3 L D O r phi →
    HasCenterData D (phiCenterLog c) O r phi →
    ∀ p ∈ D,
      |partialU D phi p| ≤ B/|p.1| ∧
      |partialV D phi p| ≤ B*|p.1*p.2|^(-1/2 : ℝ) ∧
      |partialV D (partialV D phi) p| ≤
        B*(|p.1|^(-1/2 : ℝ)*|p.2|^(-3/2 : ℝ)+
          r p*|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      |partialU D (partialV D (partialV D phi)) p| ≤
        B*(|p.1*p.2|^(-3/2 : ℝ)+|p.1|^(c^2)*|p.2|^(-c^2-1)) := by
  obtain ⟨C0,hC0,C,hC,U,hU,hU1,HU⟩ := Ria279.rr63aU_estimates7 hn hL
  refine ⟨C+1,by linarith only [hC],U,hU,hU1,?_⟩
  intro c uIn hc hu hcut O r phi D hs hd p hp
  have hs2 : IsDoubleNullSolution 2 L D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),
      hs.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have H := HU c (curveCoeffEps c L 0/4) uIn
    (RrChainB.rr63Dc2I2_backgroundParameter hn hc) hu hcut O r phi hs2 hd
  have Hfirst := H.2.2.1.2.1 p hp
  have Hsecond := H.2.2.1.2.2.1 p hp
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hsub : D ⊆ D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  have hg : ContDiffOn ℝ 3 (GarfExact.phi c) D0 :=
    (garfExact_smooth c).2.of_le (by norm_num)
  have hgD := hg.mono hsub
  have Hgar := GarfR.garfinkleApproximationProposition_boundsFromExplicitFormulas c
    ⟨by linarith only [hc0],hc1⟩ (hsub hp)
  have Hj := rr63Dc2_restrictedScalarJets hsub GarfExact.garfExact_uniqueDiff hs.2.1 hg p hp
  let f := fun q => phi q-GarfExact.phi c q
  have hf : ContDiffOn ℝ 3 f D := hs.2.2.2.2.1.sub hgD
  have hphi : ContDiffOn ℝ 3 phi D := hs.2.2.2.2.1
  have eV : EqOn (partialV D f)
      (fun q => partialV D phi q-partialV D (GarfExact.phi c) q) D := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (hphi.differentiableOn (by norm_num) q hq)
      (hgD.differentiableOn (by norm_num) q hq)
  have pv : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hphi hs.2.1
  have gv : ContDiffOn ℝ 2 (partialV D (GarfExact.phi c)) D := contDiffOn_partialV hgD hs.2.1
  have eVV : EqOn (partialV D (partialV D f))
      (fun q => partialV D (partialV D phi) q-
        partialV D (partialV D (GarfExact.phi c)) q) D := by
    intro q hq
    rw [partialV_congr eV hq]
    exact partialV_sub (hs.2.1 q hq)
      (pv.differentiableOn (by norm_num) q hq)
      (gv.differentiableOn (by norm_num) q hq)
  have pvv : ContDiffOn ℝ 1 (partialV D (partialV D phi)) D := contDiffOn_partialV pv hs.2.1
  have gvv : ContDiffOn ℝ 1 (partialV D (partialV D (GarfExact.phi c))) D :=
    contDiffOn_partialV gv hs.2.1
  have eUVV : partialU D (partialV D (partialV D f)) p =
      partialU D (partialV D (partialV D phi)) p-
        partialU D (partialV D (partialV D (GarfExact.phi c))) p := by
    rw [partialU_congr eVV hp]
    exact partialU_sub (hs.2.1 p hp)
      (pvv.differentiableOn (by norm_num) p hp)
      (gvv.differentiableOn (by norm_num) p hp)
  have hsecond := Hsecond.2.2.1
  have hthird := Hsecond.2.2.2
  change |partialV D (partialV D f) p| ≤ _ at hsecond
  change |partialU D (partialV D (partialV D f)) p| ≤ _ at hthird
  rw [eVV hp] at hsecond
  dsimp only at hsecond
  rw [Hj.2.2.1] at hsecond
  rw [eUVV,Hj.2.2.2] at hthird
  have hsum2 := abs_sub_le (partialV D (partialV D phi) p)
    (partialV D0 (partialV D0 (GarfExact.phi c)) p) 0
  have hsum3 := abs_sub_le (partialU D (partialV D (partialV D phi)) p)
    (partialU D0 (partialV D0 (partialV D0 (GarfExact.phi c))) p) 0
  simp only [sub_zero] at hsum2 hsum3
  have hr : 0 ≤ r p := (hd.1 p hp).1
  refine ⟨Hfirst.1.trans ?_,Hfirst.2.1.trans ?_,?_,?_⟩
  · gcongr; linarith only [hC]
  · gcongr; linarith only [hC]
  · have hnon : 0 ≤ |p.1|^(-1/2 : ℝ)*|p.2|^(-3/2 : ℝ) := by positivity
    have herr : 0 ≤ r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by positivity
    nlinarith only [hsum2,hsecond,Hgar.2.2.2.1,mul_nonneg hC.le hnon,herr]
  · have hnon : 0 ≤ |p.1*p.2|^(-3/2 : ℝ) := by positivity
    have herr : 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) := by positivity
    nlinarith only [hsum3,hthird,Hgar.2.2.2.2.1,mul_nonneg hC.le hnon,herr]

end CriticalCollapse.Prio7
