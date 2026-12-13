module

public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.Ri211.BndPos

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258 Geom

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1): the landed BND-POS estimate also applies to the
GT-CONT-U convention in which the centre set is the whole diagonal.
No radius lower bound is assumed. -/
theorem mainNoncollapsing_centerSetPositivity
    {k : ℕ} {Λ uIn uEps X₂ c₁ : ℝ} {a : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hX : uEps < X₂) (hc₁ : 0 < c₁)
    (d : BackwardDevelopment k Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
      centerLine a Ωd rd φd)
    (hcone : ∀ v ∈ Icc uEps X₂,
      c₁ ≤ derivWithin (fun w => rd (uEps,w)) (Icc uEps X₂) v) :
    ∀ p ∈ d.domain,
      min (1/2) c₁ ≤ partialV d.domain d.radius p ∧
      min (1/2) c₁ * (p.2-p.1) ≤ d.radius p := by
  let e : BackwardDevelopment k Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
      (kM uIn uEps X₂ ∩ centerLine) a Ωd rd φd := {
    domain := d.domain, lapse := d.lapse, radius := d.radius, scalar := d.scalar,
    sub := d.sub, relativeOpen := d.relativeOpen, past := d.past,
    contains := d.contains, solution := d.solution, data := d.data,
    positive := fun p hp hpc => d.positive p hp (fun hc => hpc ⟨d.sub hp,hc⟩),
    centre := fun p hp => d.centre p ⟨hp.1,hp.2.2⟩ }
  exact Ri211.bndPos hΛ hX hc₁ e hcone

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §2 and §6.1), continuation provider in the common xi chart.
The complete BNASM-B2 bound is retained: both the comparison region and
the supplementary full natural width occur. It is applied to the actual
maximal development and its GT-CONT-C collar. A compact half-collar
supplies the omitted lapse bound near the data, and BND-POS supplies the
radius bound. Thus neither continuation bound is added as a separate
solution hypothesis. The remaining source instantiations are DM6 and
BNASM-B2; this provider does not construct their regional inputs. -/
theorem mainNoncollapsingProposition_existenceSingleSolution_of_inputs
    {c ε Λ uIn uEps X₂ η : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {RSharp : Set (ℝ × ℝ)}
    (hΛ : Λ < 0) (huEps : uEps < 0)
    (hdata : MixedData 3 Λ uIn uEps X₂ η
      (phiCenterLog ((1-ε)*c)) XL Ω r φ)
    (hcone : ∀ v ∈ Icc uEps X₂,
      0 < derivWithin (fun w => (XL w).1) (Icc uEps X₂) v)
    (hBNASMB2 :
      ∀ d : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d →
      ∀ δc aN : ℝ, 0 < δc → 0 < aN →
        mixedCollar uIn uEps X₂ δc aN ⊆ d.domain →
        ∃ M : ℝ,
          (∀ p ∈ (d.domain ∩ RSharp) \
            mixedCollar uIn uEps X₂ (δc/4) (aN/2), d.lapse p ≤ M) ∧
          (∀ p ∈ (d.domain ∩ kM uIn uEps X₂) \
            mixedCollar uIn uEps X₂ (δc/4) (aN/2), d.lapse p ≤ M)) :
    ∃ d : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
      centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = kM uIn uEps X₂ ∧
      IsBackwardSolution c ε Λ uEps d.domain d.lapse d.radius d.scalar
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) ∧
      ContDiffOn ℝ 3 d.lapse (kM uIn uEps X₂) ∧
      ContDiffOn ℝ 4 d.radius (kM uIn uEps X₂) ∧
      ContDiffOn ℝ 3 d.scalar (kM uIn uEps X₂) ∧
      (∀ e : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
        e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
          EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain) := by
  obtain ⟨δc,hδc,_,aN,haN,_,b,hb,d,hd,hbd,_,_⟩ := gtContC hΛ hdata
  have hcol : mixedCollar uIn uEps X₂ δc aN ⊆ d.domain := hb ▸ hbd
  obtain ⟨M,_,hM⟩ := hBNASMB2 d hd δc aN hδc haN hcol
  obtain ⟨CN,hCN,_,_,hsize,_⟩ := gtContC_bounds d hδc haN hcol
  have hX : uEps < X₂ := by linarith [hdata.eta_pos,hdata.eta_right]
  have hrc : ContDiffOn ℝ 3 (fun v => (XL v).1) (Icc uEps X₂) :=
    hdata.cone_radius_regular.of_le (by norm_num)
  have hdc : ContinuousOn
      (derivWithin (fun v => (XL v).1) (Icc uEps X₂)) (Icc uEps X₂) :=
    (hrc.derivWithin (m := 0) (uniqueDiffOn_Icc hX) (by norm_num)).continuousOn
  obtain ⟨v,hv,hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hX.le) hdc
  let c₁ := derivWithin (fun w => (XL w).1) (Icc uEps X₂) v
  have hc₁ : 0 < c₁ := hcone v hv
  have hpositive := mainNoncollapsing_centerSetPositivity hΛ hX hc₁ d
    (fun w hw => by simpa [mixedDatum] using hvmin hw)
  have hglobal : ∀ p ∈ d.domain, d.lapse p ≤ max M (Real.exp CN) := by
    intro p hp
    by_cases hn : p ∈ mixedCollar uIn uEps X₂ (δc/4) (aN/2)
    · have hhalf : p ∈ closure (mixedCollar uIn uEps X₂ (δc/2) (aN/2)) := by
        apply subset_closure
        refine ⟨hn.1, ?_⟩
        rcases hn.2 with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr h
      have hlog : Real.log (d.lapse p) ≤ CN := by
        have hs := hsize p hhalf
        have hn₁ := abs_nonneg (d.radius p)
        have hn₂ := abs_nonneg (d.scalar p)
        have hn₃ := abs_nonneg (partialU d.domain d.radius p)
        have hn₄ := abs_nonneg (partialU d.domain (fun q => Real.log (d.lapse q)) p)
        have hn₅ := abs_nonneg (partialU d.domain d.scalar p)
        have hn₆ := abs_nonneg (partialV d.domain d.radius p)
        have hn₇ := abs_nonneg (partialV d.domain (fun q => Real.log (d.lapse q)) p)
        have hn₈ := abs_nonneg (partialV d.domain d.scalar p)
        linarith [le_abs_self (Real.log (d.lapse p))]
      have hh := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (d.solution.2.2.2.2.2.1 p hp)] at hh
      exact hh.trans (le_max_right _ _)
    · exact (hM p ⟨⟨hp,d.sub hp⟩,hn⟩).trans (le_max_left _ _)
  obtain ⟨_,_,_,hcontinue⟩ := Rm267.gtContM hΛ hdata d hd
  have hfull : d.domain = kM uIn uEps X₂ := by
    apply Subset.antisymm d.sub
    apply hcontinue (kM uIn uEps X₂) (min (1/2) c₁) (max M (Real.exp CN))
      (isCompact_kM _ _ _) ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩ (lt_min (by norm_num) hc₁)
    intro p hp
    exact ⟨(hpositive p hp.1.1).2,hglobal p hp.1.1⟩
  obtain ⟨_,m,_,hm,hall,hunique⟩ := gtContU_mixed_of_nonempty hΛ d
  have heq := hunique d hd
  have hallD : ∀ e : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
      centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
      EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain := by
    intro e
    obtain ⟨hes,hΩ,hr,hφ⟩ := hall e
    have hed : e.domain ⊆ d.domain := fun p hp => heq.1.symm ▸ hes hp
    exact ⟨hed,fun p hp => (heq.2.1 (hed hp)).trans (hΩ hp),
      fun p hp => (heq.2.2.1 (hed hp)).trans (hr hp),
      fun p hp => (heq.2.2.2 (hed hp)).trans (hφ hp)⟩
  refine ⟨d,hd,hfull,?_,?_,?_,?_,hallD⟩
  rotate_left 1
  · exact (d.solution.2.2.1.of_le (by norm_num)).mono (fun p hp => hfull.symm ▸ hp)
  · exact (d.solution.2.2.2.1.of_le (by norm_num)).mono (fun p hp => hfull.symm ▸ hp)
  · exact (d.solution.2.2.2.2.1.of_le (by norm_num)).mono (fun p hp => hfull.symm ▸ hp)
  refine ⟨d.solution,?_,?_⟩
  · apply nonCollapsingDataDefinition_centerNormalization hdata.u_lt _ d
    intro t ht
    unfold phiCenterLog
    exact (differentiableAt_id.neg.log (by change -t ≠ 0; linarith [ht.2])).const_mul _
  · intro v hv
    have hvc : (uEps,v) ∈ dataM uIn uEps X₂ :=
      Or.inr ⟨rfl,(d.sub hv).2.2.1,(d.sub hv).2.2.2⟩
    simpa [mixedDatum] using
      And.intro (d.data.1 hvc) (And.intro (d.data.2.1 hvc) (d.data.2.2 hvc))

end CriticalCollapse.NonColl
