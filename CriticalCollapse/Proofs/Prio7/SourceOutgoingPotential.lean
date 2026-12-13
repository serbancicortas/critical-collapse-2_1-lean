module

public import CriticalCollapse.Proofs.Prio7.SourceOutgoingGammaBounds
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingRadiusJets
public import CriticalCollapse.Proofs.Prio7.SourceIntrinsicWeights
public import CriticalCollapse.Proofs.Prio7.OutgoingMetricPotential
public import CriticalCollapse.Proofs.Prio7.RadiusComparisons

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- Graph node RR-63-DC2 (RR-63D-C2 §3.4).
The actual epsilon development supplies the potential, outgoing-radius
and interval-geometry estimates required by the commuted scalar equation.
The lapse bound is obtained via gamma with no anomalous lapse jet. -/
theorem rr63Dc2_sourceOutgoingPotential {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ B > 0, ∃ R > 0, ∃ uRR > 0, uRR ≤ 1 ∧ ∃ epsRR > 0,
      epsRR ≤ 1/16 ∧ epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) ∧ ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let P := fun q => (L/4)*S.OmegaEpsSq q-
        partialU D S.radiusEps q*partialV D S.radiusEps q/(4*(S.radiusEps q)^2)
      D ⊆ S.domain ∧ D ⊆ closure (interior D) ∧
      ∀ p ∈ D,
        p.2 < 0 ∧ (p.2-p.1)/2 ≤ S.radius p ∧
        S.radius p/3 ≤ S.radiusEps p ∧ S.radiusEps p ≤ 3*S.radius p ∧
        partialV D S.radiusEps p ∈ Icc (1/4) (3/4) ∧
        -partialU D S.radiusEps p ∈ Icc (1/4) (3/4) ∧
        1/4 ≤ -partialU D S.radius p ∧
        |partialV D (partialV D S.radiusEps) p| ≤ R/|p.2| *|p.1/p.2|^theta ∧
        (p.1 < p.2 →
          |P p| ≤ B/(S.radius p)^2 ∧
          |partialV D P p| ≤ B/((S.radius p)^2*|p.2|)*|p.1/p.2|^theta+B/(S.radius p)^3 ∧
          |partialU D (partialV D S.radiusEps) p| ≤ R*S.radius p*|p.1/p.2|^(c^2) ∧
          |partialV D (partialV D S.radiusEps) p| ≤ R*S.radius p*|p.1/p.2|^(c^2+1+theta)) := by
  obtain ⟨G,hG,UG,hUG,hUG1,eG,heG,heG16,heGP,HG⟩ := rr63Dc2_sourceOutgoingGammaBounds hn hL ht
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,HJ⟩ := rr63Db_sourceOutgoingRadiusJets hn hL ht
  obtain ⟨UV,hUV,eV,heV,_,HV⟩ := rr63B_sourceOutgoingChart hn hL
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UI,hUI,_,HI⟩ := rr63Dc2_sourceIntrinsicWeights hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UG (min UJ (min UV (min UA (min UI UO))))
  let e := min eG (min eJ eV)
  let R₀ := A+J*theta⁻¹
  let C := G*(1+R₀)
  let R := R₀+3*|L| *C/2
  let B := |L| *C*1/4+9/4+9*R/4+9*R*1/4+27/2
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity [ht.1]
  have hR : 0 < R := by dsimp [R,C]; positivity
  have hR₀R : R₀ ≤ R := by dsimp only [R]; exact le_add_of_nonneg_right (by positivity)
  have hC : G ≤ C := by
    dsimp only [C]
    rw [mul_add,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hUG' : U ≤ UG := min_le_left _ _
  have hUJ' : U ≤ UJ := (min_le_right _ _).trans (min_le_left _ _)
  have hUV' : U ≤ UV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUA' : U ≤ UA := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUI' : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUO' : U ≤ UO := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have heG' : e ≤ eG := min_le_left _ _
  have heJ' : e ≤ eJ := (min_le_right _ _).trans (min_le_left _ _)
  have heV' : e ≤ eV := (min_le_right _ _).trans (min_le_right _ _)
  have he16 := heG'.trans heG16
  have heP := heG'.trans heGP
  have hU1 := hUG'.trans hUG1
  refine ⟨B,hB,R,hR,U,lt_min hUG (lt_min hUJ (lt_min hUV (lt_min hUA (lt_min hUI hUO.1)))),
    hU1,e,lt_min heG (lt_min heJ heV),he16,heP,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D P
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hes := he.2.le.trans ((min_le_left _ _).trans he16)
  have hep := he.2.le.trans ((min_le_left _ _).trans heP)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le hes).2.2.2.1])
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hsub : D ⊆ S.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 hes
      (by linarith only [hu.1,hU1]) hep
  have horder := HO c hc uIn (liftU hUO') eps (liftE he16)
  have hcl : D ⊆ closure (interior D) := by rw [hDreg]; exact horder.2.2
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hBA := HA U e hUA' he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hIR := HI U e hUI' he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hOut := HV c hc uIn (liftU hUV') eps (liftE heV') S hdomB hdomE hdB hdE
  have hJ2 := HJ c hc uIn (liftU hUJ') eps (liftE heJ') S hdomB hdomE hdB hdE
  have hGamma := HG c hc uIn (liftU hUG') eps (liftE heG') S hdomB hdomE hdB hdE
  refine ⟨hsub,hcl,?_⟩
  intro p hp
  let ρ := S.radius p
  let X := |p.1/p.2|
  let V := |p.2|
  have hpR := hDreg ▸ hp
  have hvneg : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hV : 0 < V := abs_pos.mpr hvneg.ne
  have hX : 1 ≤ X := by
    dsimp only [X,V] at hV ⊢
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hvneg,
      abs_of_neg (hpR.2.2.1.trans_lt hvneg)]
    exact neg_le_neg hpR.2.2.1
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    rw [hDreg]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have h0 := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  have hzB := (hdB.1 _ (hsub h0)).2.mpr rfl
  have hzE := (hdE.1 _ h0).2.mpr rfl
  have hRadB := r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hpR.2.2.1
    hseg hzB (lo := 1/2) (hi := 3/4) (fun t ht' => by
      obtain ⟨_,_,_,_,_,_,hl,hh,_⟩ := hBA _ (hseg t ht')
      exact ⟨hl,hh⟩)
  have hRadE := r63b5_radiusFromOutgoing S.solutionEps.2.1
    (S.solutionEps.2.2.2.1.of_le (by norm_num)) hpR.2.2.1 hseg hzE
    (lo := 1/4) (hi := 3/4) (fun t ht' => (hOut _ (hseg t ht')).1)
  have hgap : (p.2-p.1)/2 ≤ ρ := by
    have h := hRadB.1
    simp only [Prod.mk.eta] at h
    dsimp only [ρ]
    linarith only [h]
  have hRlo : ρ/3 ≤ S.radiusEps p := by
    obtain ⟨_,hBhi⟩ := hRadB
    obtain ⟨hElo,_⟩ := hRadE
    simp only [Prod.mk.eta] at hBhi hElo
    dsimp only [ρ]
    linarith only [hElo,hBhi]
  have hRhi : S.radiusEps p ≤ 3*ρ := by
    have hh := hRadE.2
    simp only [Prod.mk.eta] at hh
    linarith only [hgap,hh,hpR.2.2.1]
  obtain ⟨hVjet,hUjet,_⟩ := hOut p hp
  obtain ⟨_,_,_,_,_hρ0,_,_,_,hbu,_,_,hbvv,_⟩ := hBA p hp
  have hIK := (hIR p hp).2
  have hpow : ρ*X^(c^2+1) = ρ*|p.1| *X^(c^2)/V := by
    rw [Real.rpow_add (zero_lt_one.trans_le hX),Real.rpow_one]
    dsimp only [X,V]
    rw [abs_div]
    ring
  have hbv : |partialV D (partialV D S.radius) p| ≤ A/V := by
    apply hbvv.trans
    change A*ρ*X^(c^2+1) ≤ A/V
    rw [mul_assoc,hpow]
    have hh := div_le_div_of_nonneg_right hIK hV.le
    exact (mul_le_mul_of_nonneg_left hh hA0).trans_eq (by ring)
  have heθ := (hJ2 p hp).1
  have hE : |partialV D (partialV D (radiusDifference S.radius S.radiusEps)) p| ≤
      J*theta⁻¹/V*X^theta := by
    refine heθ.trans ?_
    change J*eps*theta⁻¹*ρ*X^(c^2+1+theta) ≤ _
    rw [Real.rpow_add (zero_lt_one.trans_le hX)]
    calc
      _ = J*eps*theta⁻¹*(ρ*X^(c^2+1))*X^theta := by ring
      _ = J*eps*theta⁻¹*(ρ*|p.1| *X^(c^2)/V)*X^theta := by rw [hpow]
      _ ≤ J*1*theta⁻¹*(1/V)*X^theta := by
        have hε1 : eps ≤ 1 := hes.trans (by norm_num)
        have hI := div_le_div_of_nonneg_right hIK hV.le
        have hInv : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht.1.le
        gcongr
      _ = _ := by ring
  have heq : partialV D (partialV D S.radiusEps) p =
      partialV D (partialV D S.radius) p+
        partialV D (partialV D (radiusDifference S.radius S.radiusEps)) p := by
    have hb := hs.2.2.2.1
    have he' := S.solutionEps.2.2.2.1
    have hEq : EqOn (partialV D (radiusDifference S.radius S.radiusEps))
        (fun q => partialV D S.radiusEps q-partialV D S.radius q) D := fun q hq =>
      partialV_sub (hs.2.1 q hq) (he'.differentiableOn (by norm_num) q hq)
        (hb.differentiableOn (by norm_num) q hq)
    rw [partialV_congr hEq hp,partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV (he'.of_le (by norm_num)) hs.2.1 hp)
      (differentiableWithinAt_partialV (hb.of_le (by norm_num)) hs.2.1 hp)]
    ring
  have hRv : |partialV D (partialV D S.radiusEps) p| ≤ R₀/V*X^theta := by
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add hbv hE |>.trans ?_)
    calc
      _ ≤ A/V*X^theta+J*theta⁻¹/V*X^theta :=
        add_le_add_left (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hX ht.1.le)) _
      _ = _ := by dsimp [R₀]; ring
  have hRv' : |partialV D (partialV D S.radiusEps) p| ≤ R/V*X^theta :=
    hRv.trans (by gcongr)
  refine ⟨hvneg,hgap,hRlo,hRhi,hVjet,hUjet,hbu,hRv',?_⟩
  intro hlt
  have hρ : 0 < ρ := lt_of_lt_of_le (by linarith only [hlt]) hgap
  have hrv : ∀ q ∈ D, 0 < partialV D S.radiusEps q := fun q hq =>
    (by norm_num : (0:ℝ) < 1/4).trans_le (hOut q hq).1.1
  have huAbs : |partialU D S.radiusEps p| ≤ 1 := abs_le.mpr
    (by constructor <;> linarith only [hUjet.1,hUjet.2])
  have hvAbs : |partialV D S.radiusEps p| ≤ 1 := abs_le.mpr
    (by constructor <;> linarith only [hVjet.1,hVjet.2])
  have hg := (hGamma p hp).1
  have hΩ : |S.OmegaEpsSq p| ≤ G*X^(c^2) := by
    change |S.OmegaEpsSq p/partialV D S.radiusEps p| ≤ _ at hg
    rw [abs_div,abs_of_pos (hrv p hp),div_le_iff₀ (hrv p hp)] at hg
    exact hg.trans (mul_le_of_le_one_right (by positivity) (hVjet.2.trans (by norm_num)))
  have hEqUV : partialU D (partialV D S.radiusEps) p =
      (L/2)*S.OmegaEpsSq p*S.radiusEps p := by
    linarith only [(S.solutionEps.2.2.2.2.2.2 p hp).2.1]
  have hRp : 0 < S.radiusEps p := lt_of_lt_of_le (by positivity) hRlo
  have hUV : |partialU D (partialV D S.radiusEps) p| ≤ R*ρ*X^(c^2) := by
    rw [hEqUV,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hRp]
    calc
      _ ≤ |L| /2*(G*X^(c^2))*(3*ρ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΩ (by positivity)) hRhi hRp.le (by positivity)
      _ = (3*|L| *G/2)*ρ*X^(c^2) := by ring
      _ ≤ _ := by
        have h : 3*|L| *G/2 ≤ R := by
          dsimp only [R]
          nlinarith only [mul_le_mul_of_nonneg_left hC (show 0 ≤ 3*|L| by positivity),hR₀.le]
        gcongr
  have hVV : |partialV D (partialV D S.radiusEps) p| ≤ R*ρ*X^(c^2+1+theta) := by
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add hbvv heθ |>.trans ?_)
    have hpow' : X^(c^2+1) ≤ X^(c^2+1+theta) :=
      Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right ht.1.le)
    have he1 : eps ≤ 1 := hes.trans (by norm_num)
    have he0 := he.1.le
    have hInv := inv_nonneg.mpr ht.1.le
    calc
      _ ≤ A*ρ*X^(c^2+1+theta)+J*1*theta⁻¹*ρ*X^(c^2+1+theta) := by gcongr
      _ = R₀*ρ*X^(c^2+1+theta) := by dsimp only [R₀]; ring
      _ ≤ _ := by gcongr
  have hP := rr63Dc2_outgoingMetricPotential S.solutionEps hrv hp (hcl hp) hρ hV hX ht.1.le
    hG.le hR₀.le zero_le_one hRlo hRhi (hIR p hp).1 huAbs hvAbs hRv
    (hGamma p hp).1 (hGamma p hp).2
  exact ⟨hP.1,hP.2,hUV,hVV⟩

end CriticalCollapse.Prio7
