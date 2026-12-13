module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RrChainB.RegionCentre
public import CriticalCollapse.Proofs.RrChainB.I2CoveredDevelopment
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.RiEps.DifferenceFields
public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingGeometry

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps GammaCe

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.6).
A field differentiable on the union of Region I and the physical first
strip has the same incoming partial at the matching curve. Dividing
the common-chart outgoing partial by the inverse chart Jacobian
recovers its Region I outgoing partial, including at both endpoints. -/
theorem rr64c1_matchingPartials {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn eps : ℝ}, uIn ∈ Ico (-U) 0 →
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn →
      let c := b0c n
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let t := fun x => b0Vchart n (v x)
      UniqueDiffOn ℝ I ∧
      ∀ (f : ℝ × ℝ → ℝ), DifferentiableOn ℝ f (I ∪ T) →
      ∀ x ∈ Icc uIn (uEps eps),
        let p := (x,v x)
        let P := (x,t x)
        let J := 2*(n : ℝ)*|P.2|^(2*(n : ℝ)*(c^2))
        p ∈ I ∧ P ∈ D ∧ 0 < J ∧
        (f ∘ F) P = f p ∧
        partialU D (f ∘ F) P = partialU I f p ∧
        partialV D (f ∘ F) P / J = partialV I f p := by
  obtain ⟨U,hU,_,hTube⟩ := RrChainB.rr63Dc2J_uniformTube hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn eps hu he he₁ heRange c v I T D F t
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have ha : c^2 = 1-1/(2*(n : ℝ)) := b0Par_c_sq n hn
  have ha' : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [ha]
    field_simp
  obtain ⟨hce,hIn,hHalf,hInTube⟩ := hTube c eps uIn ha' he he₁ hu heRange
  have hEnd : uEps eps < 0 := uEps_neg he
  have hGap : uEps eps < v (uEps eps) := by
    have hNear := hInTube (uEps eps) (right_mem_Icc.mpr hIn.le) (-(uEps eps)/2)
      ⟨hHalf.le,le_rfl⟩
    exact (lt_add_of_pos_right _ hHalf).trans_le hNear.2.2.2
  have hI : UniqueDiffOn ℝ I :=
    RrChainB.rr63Dc2I2_regionUniqueDiff hIn hEnd hΛ hce hGap
  refine ⟨hI,?_⟩
  intro f hf x hx p P J
  have hNeg (z : ℝ) (hz : z ≤ uEps eps) : v z < 0 :=
    vCurveEps_neg c Λ eps z hΛ hce (hz.trans_lt hEnd)
  have hpI : p ∈ I := by
    have hNear := hInTube x hx 0 ⟨le_rfl,hHalf.le⟩
    have hle : x ≤ v x := by simpa only [add_zero] using hNear.2.2.2
    exact ⟨hx.1,hx.2,hle,le_rfl⟩
  have hDdef : D = MiscBGB.firstStripCommonDomain n c Λ eps uIn := by
    ext q
    rw [MiscBGB.firstStripCommonDomain_iff hn₁ hΛ he hce]
    simp only [D,c,firstStripSourceDomain,sourceStripEndpoint,sourceConeCutoff,uEps,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,b0Vchart,mem_ofPred_eq,mem_Icc,and_assoc]
  have hD : UniqueDiffOn ℝ D := by
    rw [hDdef]
    exact (MiscBGB.firstStripCommonDomain_geometry hn ha hΛ he he₁ hIn).1
  have htLe : t x ≤ t (uEps eps) :=
    (rr64c1_matchingGeometry (n := n) hΛ hce hn₀ hx.2 hEnd).2.2.1
  have hP : P ∈ D := by
    rw [hDdef,MiscBGB.firstStripCommonDomain_iff hn₁ hΛ he hce]
    exact ⟨hx,le_rfl,htLe⟩
  have hChart := MiscBGB.background_power_chart 2 hn
  have hFP : F P = p := Prod.ext rfl (hChart.leftInvOn (hNeg x hx.2))
  have hMap : MapsTo F D (I ∪ T) := by
    intro q hq
    rw [hDdef] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    have hzNeg : z.2 < 0 := hz.2.2.trans_lt (hNeg _ le_rfl)
    have hi : F (toUV n z) = z := Prod.ext rfl (hChart.leftInvOn hzNeg)
    rw [hi]
    exact Or.inr hz
  have hJP : 0 < J := mul_pos (by positivity)
    (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) (hNeg x hx.2)).ne) _)
  have hPV : P.2 < 0 := b0Vchart_neg (hNeg x hx.2)
  have hDeriv := inverseOutgoingChart_hasDerivAt n P.2
  have hInvEq : inverseOutgoingChart n = b0vOfV n :=
    funext (inverseOutgoingChart_eq_b0vOfV n)
  rw [hInvEq] at hDeriv
  have hExp : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)*c^2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ha']
    field_simp
  rw [outgoingJacobian_sourceFormula n hPV,hExp] at hDeriv
  have hDiff := hf (F P) (hMap hP)
  have hPull := hDiff.hasFDerivWithinAt.comp P
    (hasFDerivAt_fst.prodMk (hDeriv.comp_hasFDerivAt P hasFDerivAt_snd)).hasFDerivWithinAt hMap
  have hEq := hPull.fderivWithin (hD P hP)
  rw [hFP] at hDiff
  have hUi := Model2.partialU_subset subset_union_left hI hpI hDiff
  have hVi := Model2.partialV_subset subset_union_left hI hpI hDiff
  refine ⟨hpI,hP,hJP,congrArg f hFP,?_,?_⟩
  · rw [partialU,hEq]
    simpa [F,hFP,partialU,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
      smul_eq_mul] using hUi.symm
  · rw [partialV,hEq]
    change fderivWithin ℝ f (I ∪ T) (F P) (0,J*1)/J = _
    rw [hFP,mul_one,show (0,J) = J • ((0,1) : ℝ × ℝ) by simp,map_smul,smul_eq_mul,
      mul_div_cancel_left₀ _ hJP.ne']
    exact hVi.symm

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.6).
On the prescribed closed matching curve the two radius data and both
scalar-difference data in the energy calculation are exactly the
Region I traces. The normalized perturbed outgoing scalar slope is
also the raw Region I slope at the corresponding point. -/
theorem rr64c1_matchingDifferences {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn eps : ℝ}, uIn ∈ Ico (-U) 0 →
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn →
      let c := b0c n
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let t := fun x => b0Vchart n (v x)
      ∀ {r rE phi phiE : ℝ × ℝ → ℝ},
        DifferentiableOn ℝ r (I ∪ T) → DifferentiableOn ℝ rE (I ∪ T) →
        DifferentiableOn ℝ phi (I ∪ T) → DifferentiableOn ℝ phiE (I ∪ T) →
      ∀ x ∈ Icc uIn (uEps eps),
        let p := (x,v x)
        let P := (x,t x)
        let J := 2*(n : ℝ)*|P.2|^(2*(n : ℝ)*(c^2))
        p ∈ I ∧ P ∈ D ∧
        (rE ∘ F) P-(r ∘ F) P = RiEps.radiusDifference r rE p ∧
        partialU D (rE ∘ F) P-partialU D (r ∘ F) P =
          partialU I (RiEps.radiusDifference r rE) p ∧
        partialU D (phiE ∘ F) P-(1-eps)*partialU D (phi ∘ F) P =
          partialU I (RiEps.scalarDifference phi phiE eps) p ∧
        partialV D (phiE ∘ F) P/J-(1-eps)*(partialV D (phi ∘ F) P/J) =
          partialV I (RiEps.scalarDifference phi phiE eps) p ∧
        partialV D (phiE ∘ F) P/J = partialV I phiE p := by
  obtain ⟨U,hU,H⟩ := rr64c1_matchingPartials hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn eps hu he he₁ heRange c v I T D F t r rE phi phiE hr hrE hf hfE x hx p P J
  obtain ⟨hI,transfer⟩ := H hu he he₁ heRange
  obtain ⟨hpI,hPD,_,hrval,hrU,_⟩ := transfer r hr x hx
  obtain ⟨_,_,_,hrEval,hrEU,_⟩ := transfer rE hrE x hx
  obtain ⟨_,_,_,_,hfU,hfV⟩ := transfer phi hf x hx
  obtain ⟨_,_,_,_,hfEU,hfEV⟩ := transfer phiE hfE x hx
  have within (f : ℝ × ℝ → ℝ) (h : DifferentiableOn ℝ f (I ∪ T)) :
      DifferentiableWithinAt ℝ f I p := (h p (Or.inl hpI)).mono subset_union_left
  have hIp := hI p hpI
  have hra := within r hr
  have hrEa := within rE hrE
  have hfa := within phi hf
  have hfEa := within phiE hfE
  refine ⟨hpI,hPD,?_,?_,?_,?_,hfEV⟩
  · rw [hrval,hrEval]
    rfl
  · unfold RiEps.radiusDifference
    rw [hrU,hrEU,DoubleNull.partialU_sub hIp hrEa hra]
  · unfold RiEps.scalarDifference
    rw [hfU,hfEU,DoubleNull.partialU_sub hIp hfEa (hfa.const_mul _),
      GT03.partialU_const_mul _ hIp hfa]
  · unfold RiEps.scalarDifference
    rw [hfV,hfEV,DoubleNull.partialV_sub hIp hfEa (hfa.const_mul _),
      GT03.partialV_const_mul _ hIp hfa]

end CriticalCollapse.RrChainE
