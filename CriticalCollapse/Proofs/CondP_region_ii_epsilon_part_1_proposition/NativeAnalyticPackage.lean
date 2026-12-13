module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AnalyticCongruence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeCone
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294 EpsChainB
open scoped Classical
set_option autoImplicit false

/-- All native difference and incoming comparison bounds on each prescribed
development, with the background and cutoff binders in Proposition 6.4 order. -/
theorem firstStrip_nativeAnalyticPackage
    (existence : Skel.RIIE1_E)
    (closure : Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure)
    (c1 : Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null)
    (bondi : Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (incoming : Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, η₀ ≤ (2-alphaC c)/40 ∧ ∀ η ∈ Ioc (0:ℝ) η₀,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Cbg Ω rb φb ΩV rV φV,
      IsSection3to5Background n c Λ a V₀ Cbg Ω rb φb ΩV rV φV →
      let DB := regionI c Λ a ∪ CriticalCollapse.regionII c Λ a
      let P := regionIIV n c Λ a ∪ regionExt a V₀
      let un := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
      let R := fun p => if p ∈ P then rV p else (rb ∘ un) p
      let F := fun p => if p ∈ P then φV p else (φb ∘ un) p
      let J := Icc 0 (rV (a,V₀))
      let g := RiiEps.backgroundConeData n a V₀ R F
      ∃ e > 0, e ≤ min E (eps1 a) ∧ ∃ Cconv > 0, ∀ ε ∈ Ioo (0:ℝ) e,
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps a t c Λ ε
      let S := RrChainC.firstStrip c Λ a ε
      let D := I ∪ S
      D = kM a t (epsilonSeam c Λ ε) ∧ (∀ p ∈ D, p.1 = p.2 → p ∈ I) ∧
      ∀ O r f : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O r f → HasCenterData D (phiCenterLog d) O r f →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (t,v) ∧ f (t,v) = (1-ε)*φb (t,v)) →
        firstStripAnalyticRows n c Λ a ε η C D DB O r f Ω rb φb (rb ∘ un) (φb ∘ un) ∧
        let chart := Gt36.bondiMap r
        let Jε := BondiConv2.fixedUSlice (chart '' S) a
        let fε := fun ρ => f (Function.invFunOn chart S (a,ρ))
        Jε ⊆ J ∧ ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i g J ρ| ≤ Cconv * ε := by
  intro c
  obtain ⟨ηa,hηa,lim,A⟩ := firstStrip_prescribedAnalyticRows existence closure c1 bondi hn hΛ
  obtain ⟨ηs,hηs,_,Sh⟩ := firstStrip_prescribedSharpDifferences hn hΛ
  obtain ⟨ηi,hηi,_,Cv⟩ := incoming n hn Λ hΛ
  obtain ⟨_,_,Ug,hUg,Eg,hEg,G⟩ := firstStrip_prescribedGeometry existence hn hΛ
  obtain ⟨Ud,hUd,Dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨Uo,hUo,Ord⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let cap := min ηa (min ηs ηi)
  refine ⟨cap,lt_min hηa (lt_min hηs hηi),(min_le_left _ _).trans lim,?_⟩
  intro η hη
  have par {k : ℝ} (hk : cap ≤ k) : η ∈ Ioc 0 k := ⟨hη.1,hη.2.trans hk⟩
  obtain ⟨C,hC,Ua,hUa,Ea,hEa,A⟩ := A η (par (min_le_left _ _))
  obtain ⟨B,hB,Bm,hBm,Us,hUs,Es,hEs,Sh⟩ := Sh η (par (by simp [cap,min_le_iff]))
  obtain ⟨Ui,hUi,_,Ei,hEi,_,Cv⟩ := Cv η (par (by simp [cap,min_le_iff])) B hB B hB Bm hBm C hC
  let U := min Uo (min Ud (min Ug (min Ua (min Us Ui))))
  let E := min (1/16) (min Eg (min Ea (min Es Ei)))
  refine ⟨C,hC,U,lt_min hUo.1 (lt_min hUd (lt_min hUg (lt_min hUa (lt_min hUs hUi)))),
    E,lt_min (by norm_num) (lt_min hEg (lt_min hEa (lt_min hEs hEi))),?_⟩
  intro a ha V₀ hV Cbg Ω rb φb ΩV rV φV bg DB P un R F J g
  have cone {z : ℝ} (hz : U ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have hDB : DB = b0D a := Dom c (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff]))
  obtain ⟨Ov,sol,cen,paper,top,Bj,hBj,δ,hδ,regular,jets,seam,margin,der,values⟩ :=
    firstStrip_nativeCone hn hΛ ha.2 hV bg hDB
  obtain ⟨e,he,hle,Cconv,hconv,Cv⟩ := Cv a (cone (by simp [U,min_le_iff])) Bj hBj δ hδ
  have hp1 : 0 < eps1 a := he.trans_le (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hE : 0 < E := lt_min (by norm_num) (lt_min hEg (lt_min hEa (lt_min hEs hEi)))
  refine ⟨min e (min E (eps1 a)),lt_min he (lt_min hE hp1),min_le_right _ _,Cconv,hconv,?_⟩
  intro ε hε t d I S D
  have limE := hε.2.trans_le (min_le_right _ _)
  have cut {z : ℝ} (hz : E ≤ z) : ε ∈ Ioo 0 (min z (eps1 a)) := ⟨hε.1,limE.trans_le (min_le_min hz le_rfl)⟩
  obtain ⟨ht,_,hw,hK,sub,hI,hS,geo⟩ := G a (cone (by simp [U,min_le_iff])) V₀ hV Ov R F sol cen ε
    (cut (by simp [E,min_le_iff]))
  have width := (Ord c (b0c_sq_eq n hn) a (cone (min_le_left _ _)) ε (cut (min_le_left _ _))).2.1
  refine ⟨hK,?_,?_⟩
  · intro p hp eq
    have hm : p ∈ kM a t (epsilonSeam c Λ ε) := hK ▸ hp
    exact ⟨hm.1,hm.2.1,eq.le,eq.ge.trans (width p.1 ⟨hm.1,hm.2.1⟩).le⟩
  intro O r f hs hc tr
  have tr' (v : ℝ) (hv : (t,v) ∈ I) := And.intro
    ((tr v hv).1.trans (paper _ (sub (Or.inl hv))).2.1.symm)
    ((tr v hv).2.trans (congrArg ((1-ε)*·) (paper _ (sub (Or.inl hv))).2.2.symm))
  obtain ⟨ci,_,pos,_⟩ := geo O r f hs hc tr'
  have row := A a (cone (by simp [U,min_le_iff])) V₀ hV Ov R F sol cen ε (cut (by simp [E,min_le_iff]))
    O r f hs hc tr'
  have sc := Sh a (cone (by simp [U,min_le_iff])) V₀ hV Ov R F sol cen ε (cut (by simp [E,min_le_iff]))
    O r f ht sub hs hc ci tr' (fun p hp => pos p (Or.inr hp))
  have eg (p : ℝ × ℝ) (hp : p ∈ S) : un (toUV n p) = p :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hp.2.trans_lt hw))
  constructor
  · rw [hDB]
    apply firstStrip_analyticRows_congr hn hΛ ⟨hε.1,((cut (min_le_left _ _)).2.trans_le (min_le_left _ _)).trans (by norm_num : (1/16:ℝ)<1)⟩
      (fun p hp => sub (Or.inr hp)) (fun p hp => (paper p hp).1) (fun p hp => (paper p hp).2.1)
      (fun p hp => (paper p hp).2.2) _ _ row
    · rintro _ ⟨p,hp,rfl⟩
      exact ((paper p (sub (Or.inr hp))).2.1).trans (congrArg rb (eg p hp).symm)
    · rintro _ ⟨p,hp,rfl⟩
      exact ((paper p (sub (Or.inr hp))).2.2).trans (congrArg φb (eg p hp).symm)
  · change R (a,V₀) = rV (a,V₀) at top
    change ContDiffOn ℝ 3 g J at regular
    have result := Cv V₀ hV Ov R F sol cen (by simpa only [top] using regular)
      (by simpa only [top] using jets) (by simpa only [top] using seam)
      (fun v hv => ⟨(margin v hv).1,(margin v hv).2.trans_eq (congrArg (· - δ) top.symm)⟩) der values ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
      D O r f subset_union_right hs (fun p hp => pos p (Or.inr hp)) sc.2
      (fun V hV => ⟨(sc.1 _ hV).1,(sc.1 _ hV).2.2.2.2⟩)
      (fun v hv => (row.2.2 _ hv).2.2.2.1)
    simpa only [top] using result

end CriticalCollapse.Cond
