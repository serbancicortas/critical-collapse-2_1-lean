module

public import CriticalCollapse.Proofs.NonColl.PrescribedRegionISeam
public import CriticalCollapse.Proofs.NonColl.SeamClosedSideJets
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 DoubleNull Elem FrontierSeam GammaCe Geom LocRi191 MiscBGB Model2
  NCData Rrx294 RrChainB RrChainC

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, Region I input).
On the common admissible range of the full Region I seam and first-strip
existence conclusions, the Region I fields restrict from the very
development used on the strip. All Region I matching and transport
clauses then identify the data at the moving curve in that development. -/
theorem seamC3S1_regionIOnFirstStripDevelopment_of_inputs
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A)
    (hRR64B1 : type_of% (rr64B1_constructedSourceContract hn hΛ A hA.le))
    (hSEAMC3RI :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n:ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c Λ eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let left := G ∩ {p : ℝ × ℝ | p.2 ≤ a}
      let right := G ∩ {p : ℝ × ℝ | a ≤ p.2}
      let L := fun p => Real.log (Ω p)
      let ray := {u : ℝ | (u,a) ∈ G ∧ u < a}
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] φ) (u,a) = ((partialV right)^[k] φ) (u,a) ∧
        ((partialV left)^[k] L) (u,a) = ((partialV right)^[k] L) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] r) (u,a) = ((partialV right)^[k] r) (u,a)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialU left)^[i] ((partialV left)^[j] r)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] r)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] φ)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] φ)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] L)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] L)) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u ∈ ray,
        HasDerivWithinAt (fun t => Real.sqrt (r (t,a)) *
          (((partialV right)^[k] φ) (t,a) - ((partialV left)^[k] φ) (t,a))) 0 ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[k] L) (t,a) -
          ((partialV left)^[k] L) (t,a)) 0 ray u) ∧
      (∀ u ∈ ray, ∃ dφ dL : ℝ,
        HasDerivWithinAt (fun t => ((partialV left)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV left)^[3] L) (t,a)) dL ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] L) (t,a)) dL ray u) ∧
      ContDiffOn ℝ 3 r G ∧ ContDiffOn ℝ 3 φ G ∧ ContDiffOn ℝ 3 L G ∧
      ContinuousOn ((partialV G)^[4] r) G) :
    ∃ U > 0, ∃ δ > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min δ (eps1 uIn)),
      let c := b0c n
      let a := uEps eps
      let G := regionIEps uIn a c Λ eps
      let B := firstStrip c Λ uIn eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (G ∪ B) Ω r φ ∧
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
      (∀ v, (a,v) ∈ G → r (a,v) = rb (toUV n (a,v)) ∧
        φ (a,v) = (1-eps)*φb (toUV n (a,v))) ∧
      let left := G ∩ {p : ℝ × ℝ | p.2 ≤ a}
      let right := G ∩ {p : ℝ × ℝ | a ≤ p.2}
      let L := fun p => Real.log (Ω p)
      let ray := {u : ℝ | (u,a) ∈ G ∧ u < a}
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] φ) (u,a) = ((partialV right)^[k] φ) (u,a) ∧
        ((partialV left)^[k] L) (u,a) = ((partialV right)^[k] L) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] r) (u,a) = ((partialV right)^[k] r) (u,a)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialU left)^[i] ((partialV left)^[j] r)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] r)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] φ)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] φ)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] L)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] L)) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u ∈ ray,
        HasDerivWithinAt (fun t => Real.sqrt (r (t,a)) *
          (((partialV right)^[k] φ) (t,a) - ((partialV left)^[k] φ) (t,a))) 0 ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[k] L) (t,a) -
          ((partialV left)^[k] L) (t,a)) 0 ray u) ∧
      (∀ u ∈ ray, ∃ dφ dL : ℝ,
        HasDerivWithinAt (fun t => ((partialV left)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV left)^[3] L) (t,a)) dL ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] L) (t,a)) dL ray u) ∧
      ContDiffOn ℝ 3 r G ∧ ContDiffOn ℝ 3 φ G ∧ ContDiffOn ℝ 3 L G ∧
      ContinuousOn ((partialV G)^[4] r) G ∧
      ∀ p ∈ G ∩ B,
        (∀ i j, i+j ≤ 3 →
          ((partialU G)^[i] ((partialV G)^[j] φ)) p =
            ((partialU B)^[i] ((partialV B)^[j] φ)) p ∧
          ((partialU G)^[i] ((partialV G)^[j] L)) p =
            ((partialU B)^[i] ((partialV B)^[j] L)) p) ∧
        (∀ i j, i+j ≤ 4 →
          ((partialU G)^[i] ((partialV G)^[j] r)) p =
            ((partialU B)^[i] ((partialV B)^[j] r)) p) := by
  obtain ⟨U₁,hU₁,e₁,he₁,hecap,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,H₁⟩ := hRR64B1
  obtain ⟨U₂,hU₂,e₂,he₂,_,H₂⟩ := hSEAMC3RI
  let Ubg := bgSourceCutoff hn hΛ
  refine ⟨min Ubg (min U₁ U₂),lt_min (bgSourceCutoff_pos hn hΛ) (lt_min hU₁ hU₂),
    min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hSb hCb eps he c a G B
  have restrictU (u : ℝ) (h : min Ubg (min U₁ U₂) ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have restrictE (e : ℝ) (h : min e₁ e₂ ≤ e) : eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have hBg := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (restrictU Ubg (min_le_left _ _)) hV₀ hSb hCb
  have he₁' := restrictE e₁ (min_le_left _ _)
  obtain ⟨η,XL,Ωm,rm,φm,_,dev,_,hGU,hGD,hCentre,hCone,_,hBD,hB,_,_,_,_,_,source,_,hSource⟩ :=
    H₁ uIn (restrictU U₁ ((min_le_right _ _).trans (min_le_left _ _))) V₀ hV₀ Ωb rb φb
      hSb hCb eps he₁'
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    change b0c n^2 = _
    rw [b0Par_c_sq n hn]
    have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hnn]
  obtain ⟨ΩI,rI,φI,hI,hCentreI,hConeI,hPure,hRadius,hMixed,hTransport,hDifferentiated,hrI,hφI,hLI,hR₄⟩ :=
    H₂ c hc uIn
      (restrictU U₂ ((min_le_right _ _).trans (min_le_right _ _))) eps
      (restrictE e₂ (min_le_right _ _))
  have hSourceG : source.domainEps = G := hSource.2.2.1
  have hSourceR : EqOn dev.radius source.radiusEps G := hSource.2.2.2.2.1
  have ha : a < 0 := uEps_neg he.1
  have htop : a < vCurveEps c Λ eps a := source.hab
  have hce : cEps c eps ≠ 0 := by
    have heps : eps < 1 := he₁'.2.trans_le ((min_le_left _ _).trans (hecap.trans (by norm_num)))
    change (1-eps)*c ≠ 0
    exact mul_ne_zero (sub_ne_zero.mpr heps.ne') (b0Par_c_pos n hn).ne'
  have htopNeg : vCurveEps c Λ eps a < 0 := vCurveEps_neg c Λ eps a hΛ hce ha
  have haG : (a,a) ∈ G := hSourceG ▸ source.coneEps a ⟨le_rfl,htop.le⟩
  have hDevG := isDoubleNullSolution_mono dev.solution hGD hGU
  have hSame := prescribedRegionI_eq_of_C2 hΛ ha haG.1 htop
    (gtContU_solution_two hI) (gtContU_solution_two hDevG) hCentreI hCentre
    (fun v hv => by
      have h := hSourceG ▸ source.coneEps v hv
      exact (hConeI v h).1.trans
        ((hBg (a,v) ⟨haG.1,hv.1,hv.2.trans_lt htopNeg⟩).2.1.symm.trans (hCone v h).1.symm))
    (fun v hv => by
      have h := hSourceG ▸ source.coneEps v hv
      have hφ := (hBg (a,v) ⟨haG.1,hv.1,hv.2.trans_lt htopNeg⟩).2.2
      rw [(hConeI v h).2,(hCone v h).2,hφ]
      rw [div_self (b0Par_c_pos n hn).ne',one_mul])
    (fun v hv => by
      have h : (a,v) ∈ G := hSourceG ▸ source.coneEps v hv
      rw [DoubleNull.partialV_congr hSourceR h,← hSourceG,source.dRadius_eq hv]
      exact source.dRadius_pos v hv)
  have hUnion : UniqueDiffOn ℝ (G ∪ B) := by
    rintro q (hq | hq)
    · exact (hGU q hq).mono subset_union_left
    · exact (hB.2.1 q hq).mono subset_union_right
  refine ⟨dev.lapse,dev.radius,dev.scalar,isDoubleNullSolution_mono dev.solution
    (union_subset hGD hBD) hUnion,hCentre,hCone,?_⟩
  intro left right L ray
  let LI := fun p => Real.log (ΩI p)
  have hR : EqOn rI dev.radius G := fun p hp => (hSame p hp).2.1
  have hφ : EqOn φI dev.scalar G := fun p hp => (hSame p hp).2.2
  have hL : EqOn LI L G := fun p hp => congrArg Real.log (hSame p hp).1
  have hleft : left ⊆ G := inter_subset_left
  have hright : right ⊆ G := inter_subset_left
  have jet {s : Set (ℝ × ℝ)} (hs : s ⊆ G)
      {f g : ℝ × ℝ → ℝ} (eq : EqOn f g G) (i j : ℕ) :
      EqOn ((partialU s)^[i] ((partialV s)^[j] f))
        ((partialU s)^[i] ((partialV s)^[j] g)) s :=
    GGGou2.iterate_partialU_congr i (Calc.iterate_partialV_congr j (eq.mono hs))
  have lhs (u : ℝ) (hu : (u,a) ∈ G) : (u,a) ∈ left := ⟨hu,show a ≤ a from le_rfl⟩
  have rhs (u : ℝ) (hu : (u,a) ∈ G) : (u,a) ∈ right := ⟨hu,show a ≤ a from le_rfl⟩
  have move {f g : ℝ × ℝ → ℝ} (eq : EqOn f g G) (i j : ℕ)
      {u : ℝ} (hu : (u,a) ∈ G)
      (hm : ((partialU left)^[i] ((partialV left)^[j] f)) (u,a) =
        ((partialU right)^[i] ((partialV right)^[j] f)) (u,a)) :
      ((partialU left)^[i] ((partialV left)^[j] g)) (u,a) =
        ((partialU right)^[i] ((partialV right)^[j] g)) (u,a) :=
    (jet hleft eq i j (lhs u hu)).symm.trans (hm.trans (jet hright eq i j (rhs u hu)))
  refine ⟨?_,?_,?_,?_,?_,hrI.congr hR.symm,hφI.congr hφ.symm,hLI.congr hL.symm,
    hR₄.congr (Calc.iterate_partialV_congr 4 hR).symm,?_⟩
  · intro k hk h₃ u hu hu'
    obtain ⟨hp,hl⟩ := hPure k hk h₃ u hu hu'
    exact ⟨move hφ 0 k hu hp,move hL 0 k hu hl⟩
  · intro k hk h₄ u hu hu'
    exact move hR 0 k hu (hRadius k hk h₄ u hu hu')
  · intro i j hij u hu hu'
    obtain ⟨hr,hp,hl⟩ := hMixed i j hij u hu hu'
    exact ⟨move hR i j hu hr,move hφ i j hu hp,move hL i j hu hl⟩
  · intro k hk h₃ u hu
    obtain ⟨hp,hl⟩ := hTransport k hk h₃ u hu
    refine ⟨hp.congr_of_mem ?_ hu,hl.congr_of_mem ?_ hu⟩
    · intro t ht
      rw [← hR ht.1,Calc.iterate_partialV_congr k (hφ.mono hleft) (lhs t ht.1),
        Calc.iterate_partialV_congr k (hφ.mono hright) (rhs t ht.1)]
    · intro t ht
      rw [Calc.iterate_partialV_congr k (hL.mono hleft) (lhs t ht.1),
        Calc.iterate_partialV_congr k (hL.mono hright) (rhs t ht.1)]
  · intro u hu
    obtain ⟨dφ,dL,hpₗ,hpᵣ,hlₗ,hlᵣ⟩ := hDifferentiated u hu
    exact ⟨dφ,dL,hpₗ.congr_of_mem (fun t ht => (Calc.iterate_partialV_congr 3 (hφ.mono hleft) (lhs t ht.1)).symm) hu,
      hpᵣ.congr_of_mem (fun t ht => (Calc.iterate_partialV_congr 3 (hφ.mono hright) (rhs t ht.1)).symm) hu,
      hlₗ.congr_of_mem (fun t ht => (Calc.iterate_partialV_congr 3 (hL.mono hleft) (lhs t ht.1)).symm) hu,
      hlᵣ.congr_of_mem (fun t ht => (Calc.iterate_partialV_congr 3 (hL.mono hright) (rhs t ht.1)).symm) hu⟩

  · intro p hp
    have hLog : ContDiffOn ℝ 3 L dev.domain :=
      dev.solution.2.2.1.log (fun q hq => (dev.solution.2.2.2.2.2.1 q hq).ne')
    have commonJet {f : ℝ × ℝ → ℝ} (i j : ℕ)
        (hf : ContDiffOn ℝ (i+j : ℕ) f dev.domain) :
        ((partialU G)^[i] ((partialV G)^[j] f)) p =
          ((partialU B)^[i] ((partialV B)^[j] f)) p :=
      (mainNoncollapsing_mixedJetRestrict hGD hGU dev.solution.2.1 i j hf hp.1).trans
        (mainNoncollapsing_mixedJetRestrict hBD hB.2.1 dev.solution.2.1 i j hf hp.2).symm
    exact ⟨fun i j hij => ⟨commonJet i j (dev.solution.2.2.2.2.1.of_le (by exact_mod_cast hij)),
        commonJet i j (hLog.of_le (by exact_mod_cast hij))⟩,
      fun i j hij => commonJet i j (dev.solution.2.2.2.1.of_le (by exact_mod_cast hij))⟩

end CriticalCollapse.NonColl
