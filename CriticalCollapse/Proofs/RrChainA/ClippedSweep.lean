module

public import CriticalCollapse.Proofs.RrChainA.ClippedImprove
public import CriticalCollapse.Proofs.RrChainA.ClippedInitial
public import CriticalCollapse.Proofs.Boot271.Root
public import CriticalCollapse.Proofs.NonColl.CentreNormalization

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Geom LocRi191 Gcc258 Riabc272 Ria279

/-- R63B-3, RR-63B-STEPS L161–165: in a mixed development every
diagonal point is on the prescribed centre interval. Its incoming
radius derivative and both first scalar-error derivatives are fixed
by the within-domain centre data. -/
theorem r63b3_mixedCentreJets {Λ c uIn seam top : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hIn : uIn < seam)
    (d : BackwardDevelopment 3 Λ (kM uIn seam top) (dataM uIn seam top)
      centerLine (phiCenterLog c) Ωd rd φd)
    (hdata : HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar)
    (hD0 : d.domain ⊆ D0) {t : ℝ} (ht : (t,t) ∈ d.domain) :
    partialU d.domain d.radius (t,t) = -(1/2) ∧
    partialU d.domain (fun q => d.scalar q-phi c q) (t,t) = 0 ∧
    partialV d.domain (fun q => d.scalar q-phi c q) (t,t) = 0 := by
  have hdiag (s : ℝ) (hs : s ∈ Icc uIn seam) : (s,s) ∈ d.domain :=
    d.contains (Or.inl ⟨rfl,hs⟩)
  have hmem : t ∈ Icc uIn seam := ⟨(d.sub ht).1,(d.sub ht).2.1⟩
  have hz (s : ℝ) (hs : s ∈ Icc uIn seam) : d.radius (s,s) = 0 :=
    (hdata.1 _ (hdiag s hs)).2.mpr rfl
  have hdr := J0c.hasDerivWithinAt_diagonal
    (d.solution.2.2.2.1.differentiableOn (by norm_num) _ ht) hdiag
  have hD := d.solution.2.1 _ ht
  have h0 := (uniqueDiffOn_Icc hIn t hmem).eq_deriv _ hdr
    ((hasDerivWithinAt_const t (Icc uIn seam) 0).congr hz (hz t hmem))
  have hc := hdata.2 (t,t) ht rfl
  have hg := (GarfProv.explicit_center c).2 (t,t) (hD0 ht) rfl
  have hgp : ContDiffOn ℝ 1 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hφ := d.solution.2.2.2.2.1.differentiableOn (by norm_num) (t,t) ht
  have hgar := (hgp.mono hD0).differentiableOn (by norm_num) _ ht
  have eU := Model2.partialU_subset hD0 d.solution.2.1 ht
    (hgp.differentiableOn (by norm_num) _ (hD0 ht))
  have eV := Model2.partialV_subset hD0 d.solution.2.1 ht
    (hgp.differentiableOn (by norm_num) _ (hD0 ht))
  refine ⟨by linarith only [h0,hc.1],?_,?_⟩
  · rw [partialU_sub hD hφ hgar,eU,hc.2.2.1,hg.2.2.1,sub_self]
  · rw [partialV_sub hD hφ hgar,eV,hc.2.2.2.1,hg.2.2.2.1,sub_self]

/-- R63B-3, RR-63B-STEPS L161–165: the landed mixed continuation
theorem applies to the clipped bootstrap functionals. Initial and
improvement estimates are required on their source domains only. -/
theorem r63b3_clippedSweep
    {Λ c uIn seam top η : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hTop : top < 0)
    (hDM : MixedData 3 Λ uIn seam top η (phiCenterLog c) XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM uIn seam top) (dataM uIn seam top)
      centerLine (phiCenterLog c)
      (fun p => Real.exp (mixedDatum seam (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum seam (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum seam (phiCenterLog c) XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    (hcentre : HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hBP : IsBPast (kM uIn seam top) P)
    (hDataP : dataM uIn seam top ⊆ P)
    (hS : ∀ p ∈ P, |p.1|^((2-c^2*(c^2+1))/2) ≤ 1/4)
    (hInit : ∀ p ∈ dataM uIn seam top, ∀ i,
      clippedBootstrapQ c seam d.domain d.lapse d.radius d.scalar i p ≤ 1/2)
    (hImprove : ∀ G, IsCompact G → IsBPast (kM uIn seam top) G → G ⊆ d.domain ∩ P →
      (∀ p ∈ G, ∀ i, clippedBootstrapQ c seam d.domain d.lapse d.radius d.scalar i p ≤ 1) →
      ∀ p ∈ G, ∀ i, clippedBootstrapQ c seam d.domain d.lapse d.radius d.scalar i p ≤ 1/2) :
    P ⊆ d.domain ∧
    ∀ p ∈ P, ∀ i, clippedBootstrapQ c seam d.domain d.lapse d.radius d.scalar i p ≤ 1/2 := by
  let P₀ := dataM uIn seam top
  let Z := closure (P \ P₀)
  let q := clippedBootstrapQ c seam d.domain d.lapse d.radius d.scalar
  let M := 6*(|uIn|/|top|)^(c^2)
  have hS0 : seam < top := (lt_add_of_pos_right _ hDM.eta_pos).trans_le hDM.eta_right
  have hU0 : uIn < 0 := hDM.u_lt.trans (hS0.trans hTop)
  have hD0 : d.domain ⊆ D0 := fun p hp =>
    ⟨(d.sub hp).2.2.1,(d.sub hp).2.2.2.trans_lt hTop⟩
  have hZP : Z ⊆ P := closure_minimal sdiff_subset hPc.isClosed
  have hclipped {S : Set (ℝ × ℝ)} (hS : IsBPast (kM uIn seam top) S) :
      ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S := by
    intro p hp
    rw [r63b3_clippedPast_eq (hS.1 hp).1 (hS.1 hp).2.2.2]
    exact fun _ h => hS.2 p hp _ h.1 h.2
  have hDP : IsBPast (kM uIn seam top) (d.domain ∩ P) := by
    refine ⟨fun p hp => d.sub hp.1,?_⟩
    exact fun p hp z hz hzp => ⟨d.past.2 p hp.1 z hz hzp,hBP.2 p hp.2 z hz hzp⟩
  have hJet (p : ℝ × ℝ) (hp : p ∈ d.domain ∩ P) (he : p.1 = p.2) :
      partialU d.domain (fun x => d.scalar x-phi c x) p = 0 ∧
      partialV d.domain (fun x => d.scalar x-phi c x) p = 0 := by
    have hp' : p = (p.1,p.1) := Prod.ext rfl he.symm
    rw [hp']
    exact (r63b3_mixedCentreJets hDM.u_lt d hcentre hD0 (hp' ▸ hp.1)).2
  have hSol := gtContU_solution_two d.solution
  have hCont := r63b3_clippedBootstrap_continuous hSol hD0
    (inter_subset_left : d.domain ∩ P ⊆ d.domain)
    (fun p hp => (d.sub hp.1).2.1) (hclipped hDP) hJet
  have hq (i : Fin 3) : ContinuousOn (q i) (d.domain ∩ Z) := by
    have hSub : d.domain ∩ Z ⊆ d.domain ∩ P := inter_subset_inter_right _ hZP
    fin_cases i
    · exact hCont.1.mono hSub
    · exact hCont.2.1.mono hSub
    · exact hCont.2.2.mono hSub
  have hBP₀ := r63b3_mixedData_compactPast hDM.u_lt.le hS0.le
  have hprelim {G : Set (ℝ × ℝ)} (hG : IsBPast (kM uIn seam top) G)
      (hGsub : G ⊆ d.domain ∩ P) (hqG : ∀ p ∈ G, ∀ i, q i p ≤ 1)
      (p : ℝ × ℝ) (hp : p ∈ G) : (1/4)*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M := by
    have H := r63b3_clippedPreliminary hSol hcentre (fun x hx => (hGsub hx).1)
      (fun x hx => hD0 (hGsub hx).1) (fun x hx => (hG.1 hx).2.1) (hclipped hG)
      (fun x hx => hS x (hGsub hx).2)
      (fun x hx => hqG x hx 0) (fun x hx => hqG x hx 1) (fun x hx => hqG x hx 2) p hp
    have hpk := hG.1 hp
    have hp0 := hD0 (hGsub hp).1
    have hU : |p.1| ≤ |uIn| := by
      rw [abs_of_neg (hp0.1.trans_lt hp0.2),abs_of_neg hU0]
      exact neg_le_neg hpk.1
    have hV : |top| ≤ |p.2| := by
      rw [abs_of_neg hTop,abs_of_neg hp0.2]
      exact neg_le_neg hpk.2.2.2
    have hr : |p.1|/|p.2| ≤ |uIn|/|top| :=
      (div_le_div_of_nonneg_right hU (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hTop.ne) hV)
    exact ⟨by simpa only [div_eq_mul_inv,one_mul,mul_comm] using H.2.2.2.2.2.1,
      H.2.2.2.2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hr (sq_nonneg _)) (by norm_num))⟩
  have hBS0 : ∀ p ∈ P₀, (1/4)*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M :=
    hprelim hBP₀.2 (fun p hp => ⟨d.contains hp,hDataP hp⟩)
      (fun p hp i => (hInit p hp i).trans (by norm_num))
  have hBS1 (i : Fin 3) (p : ℝ × ℝ) (hp : p ∈ d.domain ∩ Z)
      (h : tauM p = 0 ∨ p ∈ P₀) : q i p ≤ 1 := by
    have hP₀ : p ∈ P₀ := h.elim (fun hTau => by
      change p.2-p.1 = 0 at hTau
      exact Or.inl ⟨by linarith only [hTau],(d.sub hp.1).1,(d.sub hp.1).2.1⟩) id
    exact (hInit p hP₀ i).trans (by norm_num)
  have hAll {G : Set (ℝ × ℝ)} (hG : G ⊆ d.domain ∩ P)
      (hGq : ∀ i, ∀ p ∈ G ∩ Z, q i p ≤ 1) :
      ∀ p ∈ G, ∀ i, q i p ≤ 1 := by
    intro p hp i
    by_cases hdata : p ∈ P₀
    · exact (hInit p hdata i).trans (by norm_num)
    · exact hGq i p ⟨hp,subset_closure ⟨(hG hp).2,hdata⟩⟩
  have hSweep := Boot271.gtContBoot_typeM (P₀ := P₀) (P := P) (m := 3)
    (c₀ := 1/4) (c₁ := 1/4) (M₀ := M) (M₁ := M)
    hΛ hDM d hmax (by norm_num) (by norm_num) hBP₀.1 hBP₀.2 hPc hBP hDataP d.contains
    q hq hBS0 hBS1
    (fun G hGc hGp _ hG H i p hp => hImprove G hGc hGp hG (hAll hG H) p hp.1 i)
    (fun _ _ hGp _ hG H p hp => hprelim hGp hG (hAll hG H) p hp.1)
  refine ⟨hSweep.1,?_⟩
  intro p hp i
  by_cases hdata : p ∈ P₀
  · exact hInit p hdata i
  · exact hSweep.2 i p (subset_closure ⟨hp,hdata⟩)

end CriticalCollapse.RrChainA
