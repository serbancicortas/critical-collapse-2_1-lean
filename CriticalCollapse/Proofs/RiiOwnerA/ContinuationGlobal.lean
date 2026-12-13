module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCut
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCentre

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set Filter Topology DoubleNull Geom LocRi191 Gcc258 CentreExt Riixi300

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): the actual compact bootstrap
solutions glue to one global classical centre-data continuation with the
quarter-radius bound and full uniqueness. This is the existence/uniqueness
part of RII-BC; the final quantitative Region II clauses are separate. -/
theorem riiBc_global_from_regionI (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ ΩI rI φI : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A ΩI rI φI →
      (∀ u ∈ Ico uIn 0, u < vCurve c Λ u) →
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω r φ ∧
        (EqOn Ω ΩI (regionI c Λ uIn) ∧ EqOn r rI (regionI c Λ uIn) ∧
          EqOn φ φI (regionI c Λ uIn)) ∧
        (∀ p ∈ D, (p.2-p.1)/4 ≤ r p) ∧
        (∀ t, uIn ≤ t → t < 0 → r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
          Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) ∧
        (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ D Ω' r' φ' →
          (∀ p ∈ D, p.1 < p.2 → 0 < r' p) →
          (∀ t, uIn ≤ t → t < 0 → r' (t,t) = 0 ∧ partialV D r' (t,t) = 1/2 ∧
            Ω' (t,t) = 1 ∧ φ' (t,t) = phiCenterLog c t) →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) := by
  obtain ⟨U,hU,HC⟩ := riiBc_cut_from_regionI n hn Λ hΛ A hA
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn ΩI rI φI hSolI hDataI hCurveI hcurve D
  classical
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hv0 : vCurve c Λ uIn < 0 := xi_vCurve_neg_of_neg hcne hΛ huIn.2
  let b := max uIn (vCurve c Λ uIn)
  have hb : b < 0 := max_lt huIn.2 hv0
  let I := {s : ℝ // uIn < s ∧ s < 0 ∧ vCurve c Λ uIn < s}
  have hex (i : I) := HC c hc uIn huIn ΩI rI φI hSolI hDataI hCurveI i
    i.property.1 i.property.2.1 i.property.2.2
  choose Ω r φ Q hsol he hrad hQ hQD hQR hneg hNQ hhalf using hex
  let P := fun i : I => centreTriangle uIn i
  let E := fun i : I => regionI c Λ uIn ∪ P i
  have hselect (p : ℝ × ℝ) (hp : p ∈ D) : ∃ i : I, p ∈ P i ∧ p.2 < i := by
    let s := max (b/2) (p.2/2)
    have hs : s < 0 := max_lt (by linarith) (by linarith [hp.2.2])
    have hus : uIn < s := (by linarith [le_max_left uIn (vCurve c Λ uIn)] : uIn < b/2).trans_le (le_max_left _ _)
    have hvs : vCurve c Λ uIn < s :=
      (by linarith [le_max_right uIn (vCurve c Λ uIn)] : vCurve c Λ uIn < b/2).trans_le (le_max_left _ _)
    have hps : p.2 < s := (by linarith [hp.2.2] : p.2 < p.2/2).trans_le (le_max_right _ _)
    exact ⟨⟨s,hus,hs,hvs⟩,⟨hp.1,hp.2.1,hps.le⟩,hps⟩
  let i₀ : I := ⟨b/2,by linarith [le_max_left uIn (vCurve c Λ uIn)],by linarith,
    by linarith [le_max_right uIn (vCurve c Λ uIn)]⟩
  let idx := fun p => if hp : p ∈ D then Classical.choose (hselect p hp) else i₀
  have hidx (p : ℝ × ℝ) (hp : p ∈ D) : p ∈ P (idx p) := by
    dsimp only [idx]
    rw [dite_eq_left hp]
    exact (Classical.choose_spec (hselect p hp)).1
  have hPD (i : I) : P i ⊆ D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_lt i.property.2.1⟩
  have hRID : regionI c Λ uIn ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hposI : ∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < rI p := by
    intro p hp hlt
    have H := hDataI.1 p hp
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  have hpos (i : I) : ∀ p ∈ E i, p.1 < p.2 → 0 < r i p := by
    intro p hp hlt
    rcases hp with hp | hp
    · rw [(he i).2.1 hp]
      exact hposI p hp hlt
    · exact (by linarith : (0:ℝ) < (p.2-p.1)/4).trans_le (hrad i p hp)
  have hcentre (i : I) (t : ℝ) (ht : (t,t) ∈ P i) :
      r i (t,t) = 0 ∧ partialV (E i) (r i) (t,t) = 1/2 ∧ Ω i (t,t) = 1 ∧
      φ i (t,t) = phiCenterLog c t := by
    have ht0 : t < 0 := ht.2.2.trans_lt i.property.2.1
    have htRI : (t,t) ∈ regionI c Λ uIn := ⟨ht.1,ht0,le_rfl,(hcurve t ⟨ht.1,ht0⟩).le⟩
    exact riiBc_centre_of_regionI (hsol i) hSolI hDataI subset_union_left
      (he i).1 (he i).2.1 (he i).2.2 htRI
  have htri (i : I) {p : ℝ × ℝ} (hp : p ∈ P i) : centreTriangle p.1 p.2 ⊆ E i := by
    intro z hz
    exact Or.inr ⟨hp.1.trans hz.1,hz.2.1,hz.2.2.trans hp.2.2⟩
  have hagree (i j : I) {p : ℝ × ℝ} (hi : p ∈ P i) (hj : p ∈ P j) :
      Ω i p = Ω j p ∧ r i p = r j p ∧ φ i p = φ j p := by
    exact gtContC_compareAt hΛ (hsol i) (hsol j) hi.2.1 (htri i hi) (htri j hj)
      (hpos i) (hpos j)
      (fun t ht => hcentre i t ⟨hi.1.trans ht.1,le_rfl,ht.2.trans hi.2.2⟩)
      (fun t ht => hcentre j t ⟨hj.1.trans ht.1,le_rfl,ht.2.trans hj.2.2⟩)
  let Ω₀ := fun p => Ω (idx p) p
  let r₀ := fun p => r (idx p) p
  let φ₀ := fun p => φ (idx p) p
  have hfields (i : I) : EqOn Ω₀ (Ω i) (P i) ∧ EqOn r₀ (r i) (P i) ∧ EqOn φ₀ (φ i) (P i) :=
    ⟨fun p hp => (hagree (idx p) i (hidx p (hPD i hp)) hp).1,
      fun p hp => (hagree (idx p) i (hidx p (hPD i hp)) hp).2.1,
      fun p hp => (hagree (idx p) i (hidx p (hPD i hp)) hp).2.2⟩
  have hD : UniqueDiffOn ℝ D := by
    intro p hp
    obtain ⟨i,hpi,_⟩ := hselect p hp
    exact (uniqueDiffOn_centreTriangle i.property.1 p hpi).mono (hPD i)
  have hSol : IsDoubleNullSolution 2 Λ D Ω₀ r₀ φ₀ := by
    apply doubleNullSolution_of_local_models (by norm_num) hD
    intro p hp
    obtain ⟨i,hpi,hpv⟩ := hselect p hp
    let O : Set (ℝ × ℝ) := {z | z.2 < i}
    have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
    have hDP : D ∩ O ⊆ P i := fun z hz => ⟨hz.1.1,hz.1.2.1,(show z.2 < (i:ℝ) from hz.2).le⟩
    refine ⟨D ∩ O,Ω i,r i,φ i,⟨hp,hpv⟩,
      Model2.isDoubleNullSolution_mono (hsol i) (hDP.trans subset_union_right) (hD.inter hO),?_,
      (hfields i).1.mono hDP,(hfields i).2.1.mono hDP,(hfields i).2.2.mono hDP⟩
    filter_upwards [hO.mem_nhds hpv] with z hz
    exact propext ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩
  have heI : EqOn Ω₀ ΩI (regionI c Λ uIn) ∧ EqOn r₀ rI (regionI c Λ uIn) ∧
      EqOn φ₀ φI (regionI c Λ uIn) :=
    ⟨fun p hp => (he (idx p)).1 hp,fun p hp => (he (idx p)).2.1 hp,
      fun p hp => (he (idx p)).2.2 hp⟩
  have hRadius : ∀ p ∈ D, (p.2-p.1)/4 ≤ r₀ p := fun p hp => hrad (idx p) p (hidx p hp)
  have hCentre : ∀ t, uIn ≤ t → t < 0 → r₀ (t,t) = 0 ∧ partialV D r₀ (t,t) = 1/2 ∧
      Ω₀ (t,t) = 1 ∧ φ₀ (t,t) = phiCenterLog c t := by
    intro t htu ht0
    exact riiBc_centre_of_regionI hSol hSolI hDataI hRID heI.1 heI.2.1 heI.2.2
      ⟨htu,ht0,le_rfl,(hcurve t ⟨htu,ht0⟩).le⟩
  refine ⟨Ω₀,r₀,φ₀,hSol,heI,hRadius,hCentre,?_⟩
  intro Ω' r' φ' hs' hp' hc'
  have H (p : ℝ × ℝ) (hp : p ∈ D) : Ω₀ p = Ω' p ∧ r₀ p = r' p ∧ φ₀ p = φ' p := by
    have htriD : centreTriangle p.1 p.2 ⊆ D :=
      fun q hq => ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans_lt hp.2.2⟩
    exact gtContC_compareAt hΛ hSol hs' hp.2.1 htriD htriD
      (fun q hq hlt => (by linarith : (0:ℝ) < (q.2-q.1)/4).trans_le (hRadius q hq)) hp'
      (fun t ht => hCentre t (hp.1.trans ht.1) (ht.2.trans_lt hp.2.2))
      (fun t ht => hc' t (hp.1.trans ht.1) (ht.2.trans_lt hp.2.2))
  exact ⟨fun p hp => (H p hp).1,fun p hp => (H p hp).2.1,fun p hp => (H p hp).2.2⟩

end CriticalCollapse.RiiOwnerA
