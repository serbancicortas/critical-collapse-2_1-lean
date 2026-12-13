module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BackgroundLift
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.RrChainD.FiniteBackground
public import CriticalCollapse.Proofs.B0ChainC.CarrierCongr
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.B0ChainC.EnergyCongr
public import CriticalCollapse.Proofs.BnChainB.BackgroundExteriorWitness
public import CriticalCollapse.Proofs.B0ChainB.Data
public import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedConsequences
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 B0ChainB Elem DoubleNull Eps290 GammaCe Gcc258 Geom LocRi191
  NCData P66ExtA Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

/-- The full-cone source fields carry the precise physical center data
used by the finite prescribed development. -/
theorem exteriorFinite_center {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hc : HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n)) :
    (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
    (∀ u ∈ Ico a 0,
      r (u,b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
      φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n a V₀) r (u,b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) := by
  obtain ⟨hPaper, hv, hm⟩ := Prio9.bn06_backgroundChart hn ha hV₀ hs
  have hAxis (u : ℝ) (hu : u ∈ Ico a 0) :
      r (u,b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
      φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n a V₀) r (u,b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2 := by
    have hp : (u,u) ∈ b0D a := ⟨hu.1,le_rfl,hu.2⟩
    have hZero := (hc.1 (u,u) hp).2.mpr rfl
    have hRow := hc.2 (u,u) hp rfl
    have hDiagSet : {s : ℝ | (s,s) ∈ b0D a} = Ico a 0 := by
      ext s
      change (a ≤ s ∧ s ≤ s ∧ s < 0) ↔ s ∈ Ico a 0
      simp [mem_Ico]
    have hu' : partialU (b0D a) (r ∘ toUV n) (u,u) = -1 / 2 :=
      CentreExt.partialU_eq_neg_half_of_centre
        (hPaper.2.2.2.1.differentiableOn (by norm_num) _ hp)
        (fun s h => (hc.1 (s,s) h).2.mpr rfl) hp
        (by simpa only [hDiagSet] using
          uniqueDiffOn_Ico a 0 u hu) hRow.1
    have hMass : hawkingMass Λ (b0D a) (paperLapse n Ω) (r ∘ toUV n) (u,u) = 0 := by
      unfold hawkingMass
      rw [hZero, hu', hRow.1, hRow.2.2.2.2.1]
      norm_num
    exact ⟨hZero,(hm (u,u) hp).symm.trans hMass,hRow.2.1,
      (hv (u,u) hp).symm.trans hRow.1⟩
  exact ⟨RrChainD.strip2_finiteBackgroundPaperJets hn hΛ ha hV₀ hs hAxis,hAxis⟩

/-- The frozen exterior bounds give the exact finite-prescribed exterior
rows after restriction to the nonnegative rectangle. -/
theorem exteriorFinite_exteriorRows {n : ℕ} {Λ a V₀ Cbg : ℝ} (hV₀ : 0 < V₀)
    {Ωp rp φp ΩV rV φV Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ωp rp φp ΩV rV φV)
    (eΩ : EqOn Ω ΩV (regionExt a V₀)) (er : EqOn r rV (regionExt a V₀))
    (eφ : EqOn φ φV (regionExt a V₀)) :
    (∀ p ∈ regionExt a V₀,
        Cbg⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ Cbg * |Real.log (-p.1)| ∧
        Cbg⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V₀) φ p| ∧
        |partialU (regionExt a V₀) φ p| ≤ Cbg * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] φ) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) φ))) p| ≤
              Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt a V₀) r p + 1 / 2| ≤
          Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt a V₀) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          Cbg * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V₀))^[i] r) p| ≤
          Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt a V₀) r p| ≤ Cbg ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt a V₀))^[i - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) r))) p| ≤
              Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        Cbg⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt a V₀) Ω p| ≤ Cbg * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] (fun p => Real.log (Ω p))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀)
              (partialV (regionExt a V₀) (fun p => Real.log (Ω p))))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) := by
  apply B0ChainC.b0In51_rows_congr eΩ er eφ
  intro p hp
  let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
  let E := regionExt a V₀
  let L := fun p => Real.log (ΩV p)
  have hsub : E ⊆ P := subset_union_right
  have hP : IsDoubleNullSolution 3 Λ P ΩV rV φV := hBg.2.2.2.1
  have hE : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV₀
  have hLog : ContDiffOn ℝ 3 L P :=
    hP.2.2.1.log (fun p hp => (hP.2.2.2.2.2.1 p hp).ne')
  obtain ⟨hmφ, hmr, hmL⟩ := CovRootA.mixedJetRegularity hP
    (fun p hp => (hBg.2.2.2.2.2.2.1 p hp).1.ne')
  have pure {f : ℝ × ℝ → ℝ} {j : ℕ} (hf : ContDiffOn ℝ j f P) :
      ((partialV E)^[j] f) p = ((partialV P)^[j] f) p :=
    CovRootA.iteratePartialV_subset hsub hP.2.1 hE j hf hp
  have mixed {f : ℝ × ℝ → ℝ} {j : ℕ} (hf : ContDiffOn ℝ 2 f P)
      (hm : ContDiffOn ℝ j (partialU P (partialV P f)) P) :
      ((partialV E)^[j] (partialU E (partialV E f))) p =
        ((partialV P)^[j] (partialU P (partialV P f))) p :=
    CovRootA.mixedIteratePartialV_subset hsub hP.2.1 hE j hf hm hp
  have ueq {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f P) :
      partialU E f p = partialU P f p :=
    Model2.partialU_subset hsub hE hp (hf.differentiableOn (by norm_num) _ (hsub hp))
  obtain ⟨hφl,hφu,hφul,hφuu,hφ1,hφ2,hφ3,hmφ1,hmφ2,hmφ3,hr0,hru0,hrAsymp,
    hrVal,hr1,hr2,hr3,hr4,hru,hmr1,hmr2,hmr3,hmr4,hΩl,hΩu,hΩu',
    hL1,hL2,hL3,hmL1,hmL2,hmL3⟩ := hBg.2.2.2.2.2.2.2 p hp
  have hφ := hP.2.2.2.2.1
  have hr := hP.2.2.2.1
  have hΩ := hP.2.2.1
  have hExp : b0c n ^ 2 + 1 + 1 = b0c n ^ 2 + 2 := by ring
  change |partialV P rV p - _| ≤ _ at hrAsymp
  refine ⟨hφl,hφu,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hΩl,hΩu,?_,?_,?_⟩
  · rw [ueq (hφ.of_le (by norm_num))]; exact hφul
  · rw [ueq (hφ.of_le (by norm_num))]; exact hφuu
  · intro j hj1 hj3
    rw [pure (hφ.of_le (by exact_mod_cast hj3))]
    interval_cases j <;> simp only [Nat.cast_ofNat, Nat.cast_one,
      Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
    · exact hφ1
    · exact hφ2
    · exact hφ3
  · intro j hj1 hj3
    rw [mixed (hφ.of_le (by norm_num)) (hmφ.of_le (by exact_mod_cast (show j - 1 ≤ 2 by omega)))]
    interval_cases j <;> simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
      Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
    · exact hmφ1
    · exact hmφ2
    · exact hmφ3
  · simpa only [sub_neg_eq_add, neg_div] using hr0
  · rw [ueq (hr.of_le (by norm_num))]; exact hru0
  · rw [show partialV E rV p = partialV P rV p from pure (hr.of_le (by norm_num) :
        ContDiffOn ℝ 1 rV P)]
    exact hrAsymp
  · intro j hj
    rw [pure (hr.of_le (by exact_mod_cast hj))]
    interval_cases j <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Function.iterate_zero_apply, Function.iterate_succ_apply', zero_mul, zero_add,
      Real.rpow_one, one_mul, hExp]
    · exact hrVal
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  · rw [ueq (hr.of_le (by norm_num))]; exact hru
  · intro j hj1 hj4
    rw [mixed (hr.of_le (by norm_num)) (hmr.of_le (by exact_mod_cast (show j - 1 ≤ 3 by omega)))]
    interval_cases j <;> simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
      Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
    · exact hmr1
    · exact hmr2
    · exact hmr3
    · exact hmr4
  · rw [ueq (hΩ.of_le (by norm_num))]; exact hΩu'
  · intro j hj1 hj3
    change |((partialV E)^[j] L) p| ≤ _
    rw [pure (hLog.of_le (by exact_mod_cast hj3))]
    interval_cases j <;> simp only [Nat.cast_ofNat, Nat.cast_one,
      Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
    · exact hL1
    · exact hL2
    · exact hL3
  · intro j hj1 hj3
    change |((partialV E)^[j - 1] (partialU E (partialV E L))) p| ≤ _
    rw [mixed (hLog.of_le (by norm_num)) (hmL.of_le (by exact_mod_cast (show j - 1 ≤ 2 by omega)))]
    interval_cases j <;> simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
      Function.iterate_succ_apply', Function.iterate_zero_apply, one_mul]
    · exact hmL1
    · exact hmL2
    · exact hmL3

/-- Two normalized backgrounds agree on the full negative paper chart.
The equality holds on the initial ray as well as in the interior. -/
theorem exteriorFinite_negativeAgreement {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hs' : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω' r' φ')
    (hc : HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n))
    (hd : ∀ t ∈ Ico a 0,
      r' (toUV n (t,t)) = 0 ∧ partialV (b0D a) (r' ∘ toUV n) (t,t) = 1/2 ∧
      paperLapse n Ω' (t,t) = 1 ∧ φ' (toUV n (t,t)) = phiCenterLog (b0c n) t)
    (hLower : ∀ p ∈ b0D a, (p.2-p.1)/2 ≤ r' (toUV n p)) :
    EqOn (paperLapse n Ω) (paperLapse n Ω') (b0D a) ∧
    EqOn (r ∘ toUV n) (r' ∘ toUV n) (b0D a) ∧
    EqOn (φ ∘ toUV n) (φ' ∘ toUV n) (b0D a) := by
  have hPaper := (CovRootA.covPaperChart_solutionAndPartialV hn ha hV₀ hs).1
  have hPaper' := (CovRootA.covPaperChart_solutionAndPartialV hn ha hV₀ hs').1
  have hEq (p : ℝ × ℝ) (hp : p ∈ b0D a) :
      paperLapse n Ω p = paperLapse n Ω' p ∧
      r (toUV n p) = r' (toUV n p) ∧ φ (toUV n p) = φ' (toUV n p) := by
    have hTri : CentreExt.centreTriangle p.1 p.2 ⊆ b0D a :=
      fun _ hq => ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans_lt hp.2.2⟩
    apply Gcc258.gtContC_compareAt hΛ hPaper hPaper' hp.2.1 hTri hTri
    · intro q hq hne
      obtain ⟨hR, hZero⟩ := hc.1 q hq
      exact lt_of_le_of_ne hR (fun e => hne.ne (hZero.mp e.symm))
    · intro q hq hlt
      exact (half_pos (sub_pos.mpr hlt)).trans_le (hLower q hq)
    · intro t ht
      have h := hTri (show (t,t) ∈ CentreExt.centreTriangle p.1 p.2 from ⟨ht.1,le_rfl,ht.2⟩)
      have hRow := hc.2 (t,t) h rfl
      exact ⟨(hc.1 (t,t) h).2.mpr rfl,hRow.1,hRow.2.2.2.2.1,hRow.2.1⟩
    · intro t ht
      exact hd t ⟨hp.1.trans ht.1,ht.2.trans_lt hp.2.2⟩
  exact ⟨fun p hp => (hEq p hp).1,fun p hp => (hEq p hp).2.1,
    fun p hp => (hEq p hp).2.2⟩

/-- Apply the finite prescribed bootstrap and Bondi bounds to the exact full-cone lift
of an arbitrary background in the corrected frozen premise. The interior
bounds are inherited by negative-chart uniqueness, and the exterior rows
come directly from the supplied background. -/
theorem exteriorFinite_attained (n : ℕ) (hn : 4 ≤ n)
    {Λ η Cbg : ℝ} (hΛ : Λ < 0) (hη : 0 < η) (hηn : η ≤ 1/(4*(n : ℝ)))
    (hCbg : 0 < Cbg) :
    ∃ U VStar C K_B : ℝ, 0 < U ∧ 0 < VStar ∧ 0 < C ∧ 0 < K_B ∧
      ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar,
      ∀ Ωp rp φp ΩV rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ωp rp φp ΩV rV φV →
      let Ω := fun p : ℝ × ℝ => if p.2 < 0 then
        2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) * Ωp (p.1, -|p.2| ^ (2 * (n : ℝ)))
        else ΩV p
      let r := fun p : ℝ × ℝ => if p.2 < 0 then rp (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
      let φ := fun p : ℝ × ℝ => if p.2 < 0 then φp (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
    let κ := kappaLN n (b0c n) Λ
    let CE := max (max Cbg (Cbg*(κ/2))) 1
    let T := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))*V₀/2
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, eps ∈ Ioo 0 ε₁ →
    let t : ℝ := uEps eps
    let S : ℝ := epsilonVSeam n (b0c n) Λ eps
    let L : ℝ := b0VGamma n t
    let center : ℝ → ℝ := phiCenterLog (cEps (b0c n) eps)
    let F : ℝ → ℝ := tildeV eps (b0c n ^ (2 : ℕ)) |t| (fun z => Ω (t,z)/partialV (b0P n a V₀) r (t,z))
    let W : ℝ := F V₀
    let Q : Set (ℝ × ℝ) := exteriorRectangle a t W
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let H : ℝ → ℝ := K ∘ Function.invFunOn F (Icc S V₀)
    let Ωdata : ℝ × ℝ → ℝ := fun p => Real.exp (Gcc258.mixedDatum t center XL p).2.1
    let rdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).1
    let φdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).2.2
    ∃ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine center
      Ωdata rdata φdata,
    IsMaximalBackwardDevelopment d ∧
    (∀ V : ℝ, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t (K V₀)) ∧
    (∀ V : ℝ, V ∈ Icc L V₀ →
      d.radius (t,K V) = r (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ (t,V)) ∧
    (∀ V : ℝ, V ∈ Ico L 0 →
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x : ℝ, x ∈ Ico t 0 → 0 < O x) ∧ O t = 1 ∧
    (∀ x : ℝ, x ∈ Ico t 0 → HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r (t,b0Vchart n s))
        (fun s => φ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    a < t ∧ t < K S ∧ S < 0 ∧ F S < 0 ∧ 0 < W ∧
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀)) (Icc S V₀) (Icc (F S) W) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc S V₀)) (Icc S V₀) (Icc (K S) (K V₀)) ∧
    (∀ w : ℝ, w ∈ Icc (F S) W →
      let z := Function.invFunOn F (Icc S V₀) w
      (outgoingChartField H d.radius (t,w),
        Real.log (outgoingChartLapse (Icc (F S) W) H d.lapse (t,w)),
        outgoingChartField H d.scalar (t,w)) =
      (r (t,z),-eps*(b0c n ^ (2 : ℕ))*(2-eps)*Real.log |t|+Real.log (Ω (t,z)),(1-eps)*φ (t,z))) ∧
    d.domain = kM a t (K V₀) ∧
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    0 < T ∧ T < V₀ ∧ 2*T ≤ W ∧ T < W ∧
    kR a t 0 T ⊆ b0P n a V₀ ∩ outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain ∧
    MapsTo (Function.invFunOn F (Icc S V₀)) (Icc 0 T) (Icc 0 (V₀/2)) ∧
    RightInvOn (Function.invFunOn F (Icc S V₀)) F (Icc 0 T) ∧
    (∀ z : ℝ, z ∈ Icc 0 T → ∃! v, v ∈ Icc 0 V₀ ∧ F v = z) ∧
    ∃ Ωw rOut φw : ℝ × ℝ → ℝ,
    EqOn Ωw (outgoingChartLapse (Icc 0 W) H d.lapse) Q ∧
    EqOn rOut (outgoingChartField H d.radius) Q ∧
    EqOn φw (outgoingChartField H d.scalar) Q ∧
    IsDoubleNullSolution 2 Λ Q Ωw rOut φw ∧
    IsDoubleNullSolution 3 Λ Q Ωw rOut φw ∧
      (∀ p : ℝ × ℝ, p ∈ Q →
        |rOut p + p.1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        |partialU Q rOut p + 1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+1) ∧
        C⁻¹ * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ≤ partialV Q rOut p ∧
        partialV Q rOut p ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] rOut) p| ≤
          C * |p.1| ^ ((i : ℝ)*((b0c n ^ (2 : ℕ))+1)+1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωw p ∧ Ωw p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] (fun p => Real.log (Ωw p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] φw) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        |partialU Q φw p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
    let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a t,
      let R := fun v => rOut (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ωw rOut (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q rOut (u,V ρ)
      let Φ := fun ρ => φw (u,V ρ)
      let N := fun ρ => partialU Q φw (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        K_B⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ K_B/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ K_B/|u|^(j+2)) ∧
        |g (R v)| ≤ K_B ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ K_B/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ K_B/|u|^j) ∧
        |N (R v)| ≤ K_B/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ K_B/|u|^(j+1)) := by
  obtain ⟨UB,VB,CB,CI,CH,hUB,hVB,hCB,hCI,hCH,hCanonical⟩ :=
    BnChainB.b0Bg_source_with_exterior_limits n hn Λ hΛ
  obtain ⟨UA,C,K_B,hUA,hC,hKB,hAttain⟩ :=
    exteriorRegionEpsilonProposition_bondiC3_prescribedFamily_finiteBackground
      n hn (C_I := CI) hΛ hη hηn hCbg
  obtain ⟨UD,hUD,hDom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let c := b0c n
  let κ := kappaLN n c Λ
  let L := Riid288.curveK c Λ
  let δ := 2 - b0alpha n
  let CE := max (max Cbg (Cbg * (κ / 2))) 1
  let W := min 1 (128 * (max (max CE (4 / κ)) 1) ^ 2)⁻¹
  have hc := b0Par_c_pos n hn
  have hcn := b0c_sq_eq n hn
  have hκ : 0 < κ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hδ : 0 < δ := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨hc4, hc1, _⟩ := Phia285.canonicalParameter_bounds hn hcn
  let UC := Riabc272.bootstrapThreshold Λ (c ^ 2) L
  have hUC : 0 < UC :=
    Riabc272.riaBc_threshold_positive hΛ hc4 hc1 (Riid288.curveK_pos c hΛ)
  obtain ⟨UP,hUP,hSmall⟩ := P66ExtA.finite_power_threshold
    (fun _ : Unit => Cbg) (fun _ => δ) (fun _ => (1 / 2 : ℝ)) (fun _ => hδ) (by norm_num)
  let U := min UA (min UB (min UD (min UC UP)))
  have hW : 0 < W := lt_min one_pos (by positivity)
  refine ⟨U,min W VB,C,K_B,lt_min hUA (lt_min hUB (lt_min hUD (lt_min hUC hUP.1))),
    lt_min hW hVB,hC,hKB,?_⟩
  intro a ha V₀ hV₀ Ωp rp φp ΩV rV φV hBg Ω r φ
  have hCut {B : ℝ} (hB : U ≤ B) : a ∈ Ico (-B) 0 :=
    ⟨(neg_le_neg hB).trans ha.1,ha.2⟩
  have haB : |a| ≤ U := by rw [abs_of_neg ha.2]; exact neg_le.mp ha.1
  have hUDle : U ≤ UD := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hD : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a :=
    hDom c hcn a (hCut hUDle)
  obtain ⟨hFull,hSol,eΩ,er,eφ,hCentre,_⟩ :=
    exteriorBackground_fullLift hn hΛ ha.2 hV₀.1 hBg hD
  rw [hFull] at hSol
  have hPhysical := And.intro hSol (exteriorFinite_center hn hΛ ha.2 hV₀.1 hSol hCentre)
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ ha.2 hV₀.1 hPhysical
  have hExt := exteriorFinite_exteriorRows hV₀.1 hBg
    (eΩ.mono subset_union_right) (er.mono subset_union_right) (eφ.mono subset_union_right)
  have hExtPos (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :
      κ / 4 * |p.1| ^ (c^2+2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (c^2+2) := by
    have hpU : |p.1| ≤ UP := by
      rw [abs_of_neg hp.2.1]
      exact (neg_le_neg hp.1).trans (by
        rw [← abs_of_neg ha.2]
        exact haB.trans (min_le_of_right_le (min_le_of_right_le
          (min_le_of_right_le (min_le_right _ _)))))
    have hSmallP : Cbg * |p.1|^δ ≤ 1 / 2 :=
      hSmall _ ⟨abs_nonneg _, hpU⟩ Unit.unit
    let A := κ / 2 * |p.1|^(c^2+2)
    have hA : 0 < A := mul_pos (half_pos hκ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    have h := (hExt p hp).2.2.2.2.2.2.2.2.1
    change |partialV (regionExt a V₀) r p - A| ≤ Cbg * (|A| * |p.1|^δ) at h
    rw [abs_of_pos hA,mul_left_comm] at h
    have hLine := (abs_le.mp h).1
    have hMul := mul_le_mul_of_nonneg_left hSmallP hA.le
    constructor
    · calc
        _ = A / 2 := by dsimp [A]; ring
        _ ≤ _ := by nlinarith only [hLine,hMul]
    · exact mul_pos (div_pos hκ (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
  have hRpos := B0ChainB.b0Rpos_fromSolution_of_inputs hn hΛ ha.2 hPhysical hExtPos hV₀.1
  have hData := fun vf (hvf : vf ∈ Ioc 0 V₀) =>
    B0ChainB.b0Data_fromSolution_of_inputs hn hΛ ha.2 hvf hPhysical hExtPos
  have hBoundB : |a| ≤ UB := haB.trans (min_le_of_right_le (min_le_left _ _))
  obtain ⟨Ω',r',φ',_,_,_,_,_,hPhysical',hMono',_,_,_,_,_,hTable',_⟩ :=
    hCanonical a V₀ hBoundB ha.2 hV₀.1 (hV₀.2.trans (min_le_right _ _))
  have hDiag := (CovRootA.covPaperCentre_fromSolution_of_inputs hn ha.2 hV₀.1 hPhysical').2
  obtain ⟨eOp,erp,eφp⟩ := exteriorFinite_negativeAgreement hn hΛ ha.2 hV₀.1
    hSol hPhysical'.1 hCentre hDiag (fun p hp => (hMono' p hp).2.2)
  let D := toUV n '' B0.regionII n Λ a
  let RI := B0.regionI n Λ a
  let RII := CriticalCollapse.regionII c Λ a
  have hRII : B0.regionII n Λ a = RII := B0ChainA.hyp51_frozen_region hn Λ a
  have hDII : D = regionIIV n c Λ a := (B0ChainA.hyp51_frozen_chart hn Λ a).1
  have hVC : ∀ u, b0VC n Λ u = coordV n (vCurve c Λ u) :=
    (B0ChainA.hyp51_frozen_chart hn Λ a).2
  have hRI : RI = CriticalCollapse.regionI c Λ a := by
    ext p
    change (_ ∧ _ ∧ _ ∧ p.2 ≤ b0vC n Λ p.1) ↔ _
    rw [B0ChainA.hyp51_frozen_curve hn]
    rfl
  have hCurveC : curveC c Λ a ⊆ CriticalCollapse.regionI c Λ a := by
    intro p hp
    have hap := hCut (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _))))
    have hCurve := Riid288.curveC_mem_regionI hΛ hc4 hc1 hap hp
    exact hCurve.2.2.2.2.2.2.1
  have hIISub : B0.regionII n Λ a ⊆ b0D a := by
    rw [hRII, ← hD]
    exact subset_union_right
  have eqO : EqOn Ω Ω' D := by
    rintro p ⟨q,hq,rfl⟩
    have hqD := hIISub hq
    exact (div_left_inj' (CovRootA.centreChartJacobian hn hqD.2.2).1.ne').mp (eOp hqD)
  have eqR : EqOn r r' D := by
    rintro p ⟨q,hq,rfl⟩
    exact erp (hIISub hq)
  have eqF : EqOn φ φ' D := by
    rintro p ⟨q,hq,rfl⟩
    exact eφp (hIISub hq)
  have hPow (v : ℝ) : b0vOfV n v = -|v| ^ (2 * n) := by
    unfold b0vOfV
    rw [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)) D RII := by
    rintro p ⟨q,hq,rfl⟩
    have hqD := hIISub hq
    have hqR : q ∈ RII := hRII ▸ hq
    simpa only [toUV,b0vOfV_b0Vchart hn hqD.2.2,Prod.mk.eta] using hqR
  have hCurve (p : ℝ × ℝ) (hp : p ∈ D) :
      (uCurve c Λ (b0vOfV n p.2),p.2) ∈ D := by
    obtain ⟨hu,hMem⟩ := RiiOwnerB.regionIIV_horizontal hn hcn hΛ (hDII ▸ hp)
    rw [hPow]
    exact hDII.symm ▸ hMem _ ⟨hu,le_rfl⟩
  let θ (r φ : ℝ × ℝ → ℝ) (v : ℝ) :=
    let p := (uCurve c Λ v,v)
    Real.sqrt (r (toUV n p)) * partialV RI (φ ∘ toUV n) p / partialV RI (r ∘ toUV n) p
  let χ (φ : ℝ × ℝ → ℝ) (u : ℝ) := φ (u,b0VC n Λ u)
  let A (r φ : ℝ × ℝ → ℝ) := phiA c Λ (θ r φ) (χ φ)
  have hApprox : EqOn (A r φ) (A r' φ') RII := by
    have hSub : CriticalCollapse.regionI c Λ a ⊆ b0D a := hD ▸ subset_union_left
    have h := RiiOwnerA.riiBc_phiA_congr (r := r ∘ toUV n) (φ := φ ∘ toUV n)
      hc.ne' hΛ ha.2 hCurveC (erp.mono hSub) (eφp.mono hSub)
    simpa only [A,θ,χ,hRI,Function.comp_apply,toUV,b0VC,B0ChainA.hyp51_frozen_curve hn,c,RII]
      using h
  obtain ⟨hTable,hRelative,hApproxRows,hMatch⟩ := hTable'
  apply hAttain a V₀ Ω r φ ha.2 (haB.trans (min_le_left _ _)) hV₀.1
    (hV₀.2.trans (min_le_left _ _))
  refine ⟨⟨hPhysical.1,hPhysical.2.2⟩,hMono,hExtPos,hRpos,hData,
    hCI,hCbg,⟨B0ChainC.b0In41_table_congr eqO eqR eqF hCurve hTable,?_,?_,?_⟩,hExt⟩
  · intro p hp
    rw [eqR hp,partialU_congr eqR hp,partialV_congr eqR hp]
    exact hRelative p hp
  · intro p hp
    have hPair := hApprox (hMap hp)
    obtain ⟨hVal,hEnergy⟩ := hApproxRows p hp
    refine ⟨?_,?_⟩
    · change |A r φ (p.1,b0vOfV n p.2)+_ - _| ≤ _
      rw [hPair]
      exact hVal
    · let E := regionIIRect n c Λ a p.1 p.2
      have eqΨ : EqOn (fun z : ℝ × ℝ => φ z - A r φ (z.1,b0vOfV n z.2))
          (fun z : ℝ × ℝ => φ' z - A r' φ' (z.1,b0vOfV n z.2)) E := by
        intro z hz
        have hzD : z ∈ D := hDII.symm ▸ hz.1
        change φ z - A r φ (z.1,b0vOfV n z.2) =
          φ' z - A r' φ' (z.1,b0vOfV n z.2)
        rw [eqF hzD,hApprox (hMap hzD)]
      have hp' : (p.1,p.2) ∈ regionIIV n c Λ a := by
        rw [Prod.mk.eta, ← hDII]
        exact hp
      have e := B0ChainC.b0_energy_congr hn hcn hΛ hp' eqΨ
      dsimp only at e hEnergy ⊢
      simp only [A,θ,χ,hVC,hPow,c,RI] at e
      simp only [hVC,hPow,c] at hEnergy ⊢
      exact e.trans_le hEnergy
  · intro u hu
    have hpR : (u,vCurve c Λ u) ∈ RII :=
      ⟨hu.1,hu.2,le_rfl,(B0ChainA.hyp51_frozen_curve hn Λ u) ▸ b0vC_neg n hΛ hu.2⟩
    have hpD : (u,b0VC n Λ u) ∈ D :=
      ⟨(u,vCurve c Λ u), hRII.symm ▸ hpR, Prod.ext rfl (hVC u).symm⟩
    change A r φ (u,b0vC n Λ u) = φ (u,b0VC n Λ u)
    have hMatch' : A r' φ' (u,b0vC n Λ u) = φ' (u,b0VC n Λ u) := hMatch u hu
    have h := hApprox hpR
    change A r φ (u,vCurve c Λ u) = A r' φ' (u,vCurve c Λ u) at h
    rw [← B0ChainA.hyp51_frozen_curve hn Λ u] at h
    exact h.trans (hMatch'.trans (eqF hpD).symm)

end CriticalCollapse.Cond
