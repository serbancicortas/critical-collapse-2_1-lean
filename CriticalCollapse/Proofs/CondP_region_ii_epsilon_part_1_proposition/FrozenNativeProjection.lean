module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AnalyticCongruence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedGeometry
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom NCData Rrx294 EpsChainB FirstStripCorrected
open scoped Classical
set_option autoImplicit false

/-- Read the native analytic estimates using the full-cone background in the
refreeze. The witness is the physical solution on the union of both regions. -/
theorem firstStrip_frozenNativeProjection (native : Skel.P_region_ii_epsilon_part_1_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, ∀ η ∈ Ioc (0:ℝ) η₀, ∀ Cbg > 0,
    ∃ A > 0, ∃ U > 0, ∃ V > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 V,
    ∀ Ω rb φb ΩV rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ a V₀ Cbg Ω rb φb ΩV rV φV →
      let DB := regionI c Λ a ∪ CriticalCollapse.regionII c Λ a
      let un := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
      let R := fun q : ℝ × ℝ => if q.2 < 0 then rb (un q) else rV q
      let F := fun q : ℝ × ℝ => if q.2 < 0 then φb (un q) else φV q
      ∃ e > 0, e ≤ eps1 a ∧ e ≤ 1 ∧ ∀ ε ∈ Ioo (0:ℝ) e,
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEpsSet c Λ a ε
      let S := regionIIEpsS1Set c Λ a ε
      let D := I ∪ S
      D = kM a t (epsilonSeam c Λ ε) ∧ t < epsilonSeam c Λ ε ∧
      S = RrChainC.firstStrip c Λ a ε ∧ D ⊆ DB ∧ UniqueDiffOn ℝ S ∧
      ∃ O r f : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O r f ∧
        HasCenterData D (phiCenterLog d) O r f ∧
        (∀ v, (t,v) ∈ D → r (t,v) = rb (t,v) ∧ f (t,v) = (1-ε)*φb (t,v)) ∧
        (∀ p ∈ D, 0 < partialV D r p) ∧
        firstStripAnalyticRows n c Λ a ε η A D DB O r f Ω rb φb R F := by
  intro c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η₀,hη₀,_,Run⟩ :=
    native n hn c (b0Par_c_pos n hn) (b0c_sq_eq n hn) Λ hΛ
  obtain ⟨_,_,Ug,hUg,Eg,hEg,G⟩ := firstStrip_prescribedGeometry FrontierSEG2.riiE1E hn hΛ
  obtain ⟨Ud,hUd,Dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨Uo,hUo,Ord⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη Cbg hCbg
  obtain ⟨A,hA,Un,hUn,V,hV,_,_,_,run⟩ := Run η hη Cbg hCbg
  let U := min Un (min Ug (min Ud Uo))
  refine ⟨A,hA,U,lt_min hUn (lt_min hUg (lt_min hUd hUo.1)),V,hV,?_⟩
  intro a ha V₀ hV₀ Ω rb φb ΩV rV φV bg DB un R F
  have cone {Z : ℝ} (hz : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  obtain ⟨_,_,run⟩ := run a (cone (min_le_left _ _))
  obtain ⟨en,hen,hcap,_,_,run⟩ := run V₀ hV₀ Ω rb φb ΩV rV φV bg
  have dom : DB = b0D a := Dom c (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff]))
  obtain ⟨full,bs,_,_,_,bc,paper,_⟩ := firstStrip_fullConeBackground hn hΛ ha.2 hV₀.1 bg dom
  let e := min en (min Eg (1/16))
  refine ⟨e,lt_min hen (lt_min hEg (by norm_num)),(min_le_left _ _).trans (hcap.trans (min_le_right _ _)),
    (show e ≤ 1/16 by simp [e,min_le_iff]).trans (by norm_num),?_⟩
  intro ε he t d I S D
  have he₁ : ε < 1 := (he.2.trans_le (show e ≤ 1/16 by simp [e,min_le_iff])).trans (by norm_num)
  have hεn : ε ∈ Ioo 0 en := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have hεg : ε ∈ Ioo 0 (min Eg (eps1 a)) := ⟨he.1,lt_min (he.2.trans_le (min_le_of_right_le (min_le_left _ _)))
    (hεn.2.trans_le (hcap.trans (min_le_right _ _)))⟩
  obtain ⟨ht,htw,hw,hK,hsub,hI,hS,geo⟩ := G a (cone (by simp [U,min_le_iff])) V₀ hV₀.1 _ _ _ (full ▸ bs) bc ε hεg
  have eqD : D = regionIEps a t c Λ ε ∪ RrChainC.firstStrip c Λ a ε := congrArg₂ (· ∪ ·) hI hS
  have hDom := eqD.trans hK
  have centers (p : ℝ × ℝ) (hp : p ∈ regionIEps a t c Λ ε ∪ RrChainC.firstStrip c Λ a ε)
      (eq : p.1 = p.2) : p ∈ regionIEps a t c Λ ε := by
    have hm := (show p ∈ kM a t (epsilonSeam c Λ ε) from hK ▸ hp)
    have w := (Ord c (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff])) ε
      ⟨he.1,lt_min (he.2.trans_le (show e ≤ 1/16 by simp [e,min_le_iff])) (hεg.2.trans_le (min_le_right _ _))⟩).2.1
    exact ⟨hm.1,hm.2.1,eq.le,eq.ge.trans (w p.1 ⟨hm.1,hm.2.1⟩).le⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,dev,_,ui,_,centre,tr,cover,_,_,strip,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,energy,first,bondi,_⟩ := run ε hεn
  obtain ⟨devD,hs,hc⟩ := firstStrip_frozenPhysicalData dev cover hK ui centre centers
  have tr0 (v : ℝ) (hv : (t,v) ∈ regionIEps a t c Λ ε) := And.intro
    ((tr v hv).1.trans (paper _ (hsub (Or.inl hv))).2.1.symm)
    ((tr v hv).2.trans (congrArg ((1-ε)*·) (paper _ (hsub (Or.inl hv))).2.2.symm))
  obtain ⟨_,trD,hpos,_⟩ := geo dev.lapse dev.radius dev.scalar hs hc tr0
  have hd : dev.domain = D := devD.trans eqD.symm
  have subD : D ⊆ DB := fun p hp => dom.symm ▸ hsub (eqD ▸ hp)
  refine ⟨hDom,htw,hS,subD,(show UniqueDiffOn ℝ S from (congrArg (UniqueDiffOn ℝ) hS).mpr strip.2.1),dev.lapse,dev.radius,dev.scalar,
    eqD.symm ▸ hs,eqD.symm ▸ hc,?_,eqD.symm ▸ hpos,?_⟩
  · intro v hv
    have hp := eqD ▸ hv
    exact ⟨(trD v hp).1.trans (paper _ (hsub hp)).2.1,
      (trD v hp).2.trans (congrArg ((1-ε)*·) (paper _ (hsub hp)).2.2)⟩
  · rw [← hd]
    apply firstStrip_analyticRows_congr hn hΛ ⟨he.1,he₁⟩ (fun p hp => dom.symm ▸ hsub (Or.inr hp))
      (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) _ _ 
      (show firstStripAnalyticRows n c Λ a ε η A dev.domain DB dev.lapse dev.radius dev.scalar
        Ω rb φb (rb ∘ un) (φb ∘ un) from ⟨energy,first,bondi⟩)
    · rintro _ ⟨p,hp,rfl⟩
      exact (if_pos (b0Vchart_neg (n:=n) (hp.2.trans_lt hw))).symm
    · rintro _ ⟨p,hp,rfl⟩
      exact (if_pos (b0Vchart_neg (n:=n) (hp.2.trans_lt hw))).symm

end CriticalCollapse.Cond
