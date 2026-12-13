module

public import CriticalCollapse.Proofs.BnChainA.CommonConeVertex
public import CriticalCollapse.Proofs.Gcc258.Data
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA GammaCe Gcc258 Geom LocRi191

/-- STRIP2-CLOSE §2.10 and Definition 6.1. The restriction of the
prescribed common-chart mixed datum to the complete first-strip cone
is the original epsilon datum. The lapse identity includes the
cancellation of the physical V Jacobian. -/
theorem strip2B_firstStripCommonDatum {n : ℕ} (hn : 4 ≤ n)
    {Λ uEnd eps v vStar V0 : ℝ}
    (huv : uEnd < v) (hv : v ≤ vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (D : NonCollapsingInteriorData uEnd eps Λ) {R P G : ℝ → ℝ}
    (hTrace : ∀ V ∈ Ico (b0VGamma n uEnd) 0,
      R V = D.radiusEps (uEnd,inverseOutgoingChart n V) ∧
      P V = D.phiEps (uEnd,inverseOutgoingChart n V) ∧
      G V = outgoingJacobian n V * D.OmegaEpsSq (uEnd,inverseOutgoingChart n V)) :
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n uEnd) V0)
    let Xi := Icc uEnd (H V0)
    ∀ t ∈ Icc uEnd v,
      R (F t) = D.radiusEps (uEnd,t) ∧
      Real.exp (Real.log (derivWithin F Xi t * G (F t))) = D.OmegaEpsSq (uEnd,t) ∧
      P (F t) = D.phiEps (uEnd,t) := by
  intro H F Xi
  have hn1 : 1 ≤ n := by omega
  have huvStar := huv.trans_le hv
  have hData (t : ℝ) (ht : t ∈ Icc uEnd vStar) :
      R (b0Vchart n t) = D.radiusEps (uEnd,t) ∧
      G (b0Vchart n t) = (2*(n:ℝ)*|b0Vchart n t|^(2*(n:ℝ)-1)) * D.OmegaEpsSq (uEnd,t) ∧
      P (b0Vchart n t) = D.phiEps (uEnd,t) := by
    have ht0 := ht.2.trans_lt hStar
    have htV : b0Vchart n t < 0 := b0Vchart_neg ht0
    obtain ⟨hr,hp,hg⟩ := hTrace (b0Vchart n t)
      ⟨(b0Vchart_le_iff hn1 D.ha ht0).2 ht.1,htV⟩
    rw [bnc01_power_inverse hn1 ht0] at hr hp hg
    rw [outgoingJacobian_sourceFormula n htV,
      Nat.cast_sub (by omega : 1 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat] at hg
    exact ⟨hr,by simpa only [Nat.cast_one] using hg,hp⟩
  have h := bndO1_common_cone_negative_trace hn huvStar hStar hV0 hData
  intro t ht
  obtain ⟨hr,hg,hp⟩ := h t ⟨ht.1,ht.2.trans hv⟩
  change Real.log (derivWithin F Xi t * G (F t)) = Real.log (D.OmegaEpsSq (uEnd,t)) at hg
  have hpos := D.solutionEps.2.2.2.2.2.1 _ (D.coneEps t ⟨ht.1,ht.2.trans_lt (hv.trans_lt hStar)⟩)
  exact ⟨hr,by rw [hg,Real.exp_log hpos],hp⟩

/-- STRIP2-CLOSE §2.10. An original-coordinate solution on the entire
truncated domain realizes the prescribed mixed datum when its original
cone values and centre datum agree. The construction includes the
vertex and preserves the original frozen derivatives. -/
def strip2B_firstStripDevelopment {Λ uIn uEnd v : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hv : uEnd < v)
    (hSol : IsDoubleNullSolution 3 Λ (kM uIn uEnd v) Ω r φ)
    (hCentre : HasCenterData (kM uIn uEnd v) a Ω r φ)
    (hCone : ∀ t ∈ Icc uEnd v,
      r (uEnd,t) = (XL t).1 ∧ Ω (uEnd,t) = Real.exp (XL t).2.1 ∧
      φ (uEnd,t) = (XL t).2.2) :
    BackwardDevelopment 3 Λ (kM uIn uEnd v) (dataM uIn uEnd v)
      centerLine a (fun p => Real.exp (mixedDatum uEnd a XL p).2.1)
      (fun p => (mixedDatum uEnd a XL p).1) (fun p => (mixedDatum uEnd a XL p).2.2) := by
  let Q := kM uIn uEnd v
  have hData (p : ℝ × ℝ) (hp : p ∈ dataM uIn uEnd v) :
      p ∈ Q ∧ Ω p = Real.exp (mixedDatum uEnd a XL p).2.1 ∧
        r p = (mixedDatum uEnd a XL p).1 ∧ φ p = (mixedDatum uEnd a XL p).2.2 := by
    have hout (he : p.1 = uEnd) (ht : p.2 ∈ Icc uEnd v) :
        p ∈ Q ∧ Ω p = Real.exp (mixedDatum uEnd a XL p).2.1 ∧
          r p = (mixedDatum uEnd a XL p).1 ∧ φ p = (mixedDatum uEnd a XL p).2.2 := by
      obtain ⟨x,t⟩ := p
      change x = uEnd at he
      subst x
      obtain ⟨hr,hΩ,hφ⟩ := hCone t ht
      exact ⟨⟨hu.le,le_rfl,ht.1,ht.2⟩,by simpa only [mixedDatum,ite_true] using ⟨hΩ,hr,hφ⟩⟩
    rcases hp with ⟨hc,ha,hb⟩ | ⟨he,hlo,hhi⟩
    · by_cases he : p.1 = uEnd
      · exact hout he ⟨(hc.symm.trans he).ge,(hc.symm.trans he).le.trans hv.le⟩
      · have hpQ : p ∈ Q := ⟨ha,hb,hc.le,hc.symm.le.trans (hb.trans hv.le)⟩
        have hd := hCentre.2 p hpQ hc
        refine ⟨hpQ,?_,?_,?_⟩
        · simpa only [mixedDatum,ite_eq_right he,Real.exp_zero] using hd.2.2.2.2.1
        · simpa only [mixedDatum,ite_eq_right he] using (hCentre.1 p hpQ).2.mpr hc
        · simpa only [mixedDatum,ite_eq_right he] using hd.2.1
    · exact hout he ⟨hlo,hhi⟩
  exact {
    domain := Q
    lapse := Ω
    radius := r
    scalar := φ
    sub := Subset.rfl
    relativeOpen := ⟨univ,isOpen_univ,(univ_inter _).symm⟩
    past := ⟨Subset.rfl,fun _ _ _ hp _ => hp⟩
    contains := fun p hp => (hData p hp).1
    solution := hSol
    data := ⟨fun p hp => (hData p hp).2.1,fun p hp => (hData p hp).2.2.1,
      fun p hp => (hData p hp).2.2.2⟩
    positive := fun p hp hc => lt_of_le_of_ne (hCentre.1 p hp).1
      (fun h => hc ((hCentre.1 p hp).2.mp h.symm))
    centre := fun p hp => by
      have hh := hCentre.2 p hp.1 hp.2
      exact ⟨(hCentre.1 p hp.1).2.mpr hp.2,hh.1,hh.2.2.2.2.1,hh.2.1⟩ }

end CriticalCollapse.RrChainC
