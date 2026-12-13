module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.Background64
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.FirstStripSize

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainA BnChainB Elem FrontierBP Geom NCData
  RrChainC Rrx294

open scoped Classical

set_option autoImplicit false

/-- The spliced background in the last conjunct of Proposition 6.4 induces
the standing datum on its full closed radial image. -/
private theorem owner_background_datum {n : ℕ} {Λ κ CE CI u V₀ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hu : u < 0) (hV : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} (bg : IsB0Background n Λ κ CE CI u V₀ Ω r φ) :
    let P := regionIIV n (b0c n) Λ u ∪ {p : ℝ × ℝ | u ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
    let field := fun (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) =>
      if p ∈ P then g p else g (toUV n (p.1,b0vOfV n p.2))
    EqOn (RiiEps.backgroundConeData n u V₀ (field r) (field φ))
      (initialScalar n u V₀ r φ) (Icc 0 (r (u,V₀))) := by
  intro P field
  let I := Icc (b0VGamma n u) V₀
  have mem (g : ℝ × ℝ → ℝ) (v : ℝ) (hv : v ∈ I) : field g (u,v) = g (u,v) := by
    by_cases hin : (u,v) ∈ P
    · simp [field,hin]
    · have neg : v < 0 := lt_of_not_ge (fun h => hin (Or.inr ⟨le_rfl,hu,h,hv.2⟩))
      simp [field,hin,toUV,b0Vchart_b0vOfV (by omega : 1 ≤ n) neg]
  have hκ := NegativeCut.background_coefficient hn hΛ hu hV bg
  subst κ
  have gauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu bg.1 bg.2.2.1 hV
  have mono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc
    gauge.1.continuousOn (fun v hv => (gauge.2.1 v hv).2)
  have width : b0VGamma n u ≤ V₀ := (b0Vchart_neg hu).le.trans hV.le
  have image := gauge.1.continuousOn.image_Icc_of_monotoneOn width mono.monotoneOn
  have zero := (bg.1.2.2 u ⟨le_rfl,hu⟩).1
  change gaugeF u r '' I = Icc (2*r (u,b0VGamma n u)) (2*r (u,V₀)) at image
  rw [zero,mul_zero] at image
  have eq : EqOn (gaugeF u r) (gaugeF u (field r)) I := fun v hv => by
    simp only [gaugeF,mem r v hv]
  intro ρ hρ
  have hρ' : 2*ρ ∈ gaugeF u r '' I := image.symm ▸
    ⟨mul_nonneg (by norm_num) hρ.1,mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩
  obtain ⟨v,hv,hvρ⟩ := hρ'
  have atOld := mono.injOn.leftInvOn_invFunOn hv
  have atNew := (mono.congr eq).injOn.leftInvOn_invFunOn hv
  change invFunOn (gaugeF u (field r)) I (gaugeF u (field r) v) = v at atNew
  rw [← eq hv,hvρ] at atNew
  rw [hvρ] at atOld
  change field φ (u,invFunOn (gaugeF u (field r)) I (2*ρ)) =
    φ (u,invFunOn (gaugeF u r) I (2*ρ))
  rw [atNew,atOld,mem φ v hv]

/-- Prop. 6.4 supplies all three orders on any retained cone with these
prescribed lower fields. Its constant and cutoff are chosen before ε. -/
theorem COV_NEGFAM_first_strip_at_eta (owner : Skel.P_region_ii_epsilon_part_1_proposition)
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) η₀, ∀ κ CE CI : ℝ,
    ∃ U > (0:ℝ), ∃ W > (0:ℝ), ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 W,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ, IsB0Background n Λ κ CE CI u V₀ Ωb rb φb →
    ∃ τ > (0:ℝ), ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
    ∀ (X : ℝ) (K : ℝ → ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    RetainedFirstStrip n Λ u ε X K Ω r φ rb φb →
    let c := b0c n
    let z := vCurveEps c Λ ε u
    let s := epsilonSeam c Λ ε
    let J := Icc (r (u,z)) (r (u,s))
    let Jb := Icc 0 (rb (u,V₀))
    J ⊆ Jb ∧ ∀ ρ ∈ J, ∀ j ≤ 2,
      |iteratedDerivWithin j (coneDatum u u X r φ) J ρ -
        iteratedDerivWithin j (initialScalar n u V₀ rb φb) Jb ρ| ≤ B*ε := by
  let c := b0c n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η₀,hη₀,_,run⟩ :=
    owner n hn c (b0Par_c_pos n hn) (b0c_sq_eq n hn) Λ hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη κ CE CI
  obtain ⟨Cbg,hCbg,UB,hUB,bridge⟩ := COV_NEGFAM_section3to5_background n hn Λ hΛ κ CE CI
  obtain ⟨_,_,U,hU,W,hW,_,_,_,cones⟩ := run η hη Cbg hCbg
  refine ⟨min U UB,lt_min hU hUB,W,hW,?_⟩
  intro u hu V₀ hV Ωb rb φb bg
  have hbg := bridge u ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩ V₀ hV.1 Ωb rb φb bg
  obtain ⟨_,_,atV⟩ := cones u ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  obtain ⟨τ,hτ,_,B,hB,each⟩ := atV V₀ hV _ _ _ _ _ _ hbg
  refine ⟨τ,hτ,B,hB,?_⟩
  intro ε he X K Ω r φ selected c' z s J Jb
  obtain ⟨_,_,hut,hts,hs0,huz,hzs,hsX,hSol,hAxis,hSlope,hTrace,hMono⟩ := selected
  let t := uEps ε
  let P := kM u t s
  let S := firstStrip c Λ u ε
  obtain ⟨_,_,_,_,_,_,_,_,_,d,_,_,_,_,hTop,hFull,_,_,_,_,_,_,_,_,src,k,hk,tail⟩ := each ε he
  let chart := Gt36.bondiMap d.radius
  let Jd := BondiConv2.fixedUSlice (chart '' S) u
  let fd := fun ρ => d.scalar (invFunOn chart S (u,ρ))
  let Pb := regionIIV n c Λ u ∪ {p : ℝ × ℝ | u ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
  let field := fun (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) =>
    if p ∈ Pb then g p else g (toUV n (p.1,b0vOfV n p.2))
  let fb := RiiEps.backgroundConeData n u V₀ (field rb) (field φb)
  have cmp : Jd ⊆ Jb ∧ ∀ ρ ∈ Jd, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fd Jd ρ - iteratedDerivWithin i fb Jb ρ| ≤ B*ε := by
    iterate 30 replace tail := tail.2
    exact tail
  have hD : d.domain = P := Subset.antisymm d.sub hFull
  have ds := d.solution
  rw [hD] at ds
  obtain ⟨_,hr,hφ⟩ := bnasm_covered_cone_uniqueness hΛ hut hts hSol ds
    (fun p hp off => lt_of_le_of_ne (hAxis.1 p hp).1
      (Ne.symm fun hz => off ((hAxis.1 p hp).2.mp hz)))
    (fun p hp off => d.positive p (hFull hp) off)
    (fun p hp => ⟨(hAxis.1 p hp.1).2.mpr hp.2,(hAxis.2 p hp.1 hp.2).1,
      (hAxis.2 p hp.1 hp.2).2.2.2.2.1,(hAxis.2 p hp.1 hp.2).2.1⟩)
    (fun p hp => by simpa only [hD] using d.centre p ⟨hFull hp.1,hp.2⟩)
    hSlope (fun v hv => by
      have hd := hTop v ⟨hut.le,le_rfl,hv⟩
      exact ⟨hd.1.trans (hTrace v hv).1.symm,hd.2.trans (hTrace v hv).2.symm⟩)
  let L := Icc z s
  let R := fun v => r (u,v)
  have label (v : ℝ) (hv : v ∈ L) : (u,v) ∈ P := ⟨le_rfl,hut.le,huz.trans hv.1,hv.2⟩
  have slice (v : ℝ) : (u,v) ∈ S ↔ v ∈ L :=
    ⟨fun h => ⟨h.1.2.2.1,h.2⟩,fun h => ⟨⟨le_rfl,hut.le,h.1,h.2.trans hs0.le⟩,h.2⟩⟩
  have sub : L ⊆ Icc u X := Icc_subset_Icc huz hsX
  have cont : ContinuousOn R L := hSol.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) label
  have image : R '' L = J := cont.image_Icc_of_monotoneOn hzs (hMono.mono sub).monotoneOn
  have eqJ : Jd = J := by
    rw [← image]
    ext ρ
    constructor
    · rintro ⟨⟨v,w⟩,hw,eq⟩
      have vEq : v = u := congrArg Prod.fst eq
      subst v
      exact ⟨w,(slice w).mp hw,(hr (label w ((slice w).mp hw))).trans (congrArg Prod.snd eq)⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(u,w),(slice w).mpr hw,Prod.ext rfl (hr (label w hw)).symm⟩
  have eqData : EqOn (coneDatum u u X r φ) fd J := by
    intro ρ hρ
    have hρd : ρ ∈ Jd := eqJ.symm ▸ hρ
    obtain ⟨hp,heq⟩ := invFunOn_pos (show (u,ρ) ∈ chart '' S from hρd)
    let p := invFunOn chart S (u,ρ)
    have hp₁ : p.1 = u := congrArg Prod.fst heq
    have hp₂ : d.radius p = ρ := congrArg Prod.snd heq
    have hpair : (u,p.2) = p := Prod.ext hp₁.symm rfl
    have hv := (slice p.2).mp (hpair.symm ▸ hp)
    have hvρ : r (u,p.2) = ρ := (hr (label p.2 hv)).trans (hpair.symm ▸ hp₂)
    have hInv := hMono.injOn.leftInvOn_invFunOn (sub hv)
    change invFunOn (fun v => r (u,v)) (Icc u X) (r (u,p.2)) = p.2 at hInv
    rw [hvρ] at hInv
    change φ (u,invFunOn (fun v => r (u,v)) (Icc u X) ρ) = d.scalar p
    rw [hInv, hφ (label p.2 hv),hpair]
  rw [eqJ] at cmp
  refine ⟨cmp.1,?_⟩
  have eqBg := owner_background_datum hn hΛ hu.2 hV.1 bg
  intro ρ hρ j hj
  rw [iteratedDerivWithin_congr eqData hρ,← iteratedDerivWithin_congr eqBg (cmp.1 hρ)]
  exact cmp.2 ρ hρ j hj

/-- The closed first-strip comparison at the upper admissible exponent. -/
theorem COV_NEGFAM_first_strip_of_prop64 (owner : Skel.P_region_ii_epsilon_part_1_proposition)
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (κ CE CI : ℝ) :
    ∃ U > (0:ℝ), ∃ W > (0:ℝ), ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 W,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ, IsB0Background n Λ κ CE CI u V₀ Ωb rb φb →
    ∃ τ > (0:ℝ), ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
    ∀ (X : ℝ) (K : ℝ → ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    RetainedFirstStrip n Λ u ε X K Ω r φ rb φb →
    let c := b0c n
    let z := vCurveEps c Λ ε u
    let s := epsilonSeam c Λ ε
    let J := Icc (r (u,z)) (r (u,s))
    let Jb := Icc 0 (rb (u,V₀))
    J ⊆ Jb ∧ ∀ ρ ∈ J, ∀ j ≤ 2,
      |iteratedDerivWithin j (coneDatum u u X r φ) J ρ -
        iteratedDerivWithin j (initialScalar n u V₀ rb φb) Jb ρ| ≤ B*ε := by
  obtain ⟨η₀,hη₀,run⟩ := COV_NEGFAM_first_strip_at_eta owner hn hΛ
  exact run η₀ ⟨hη₀,le_rfl⟩ κ CE CI

end CriticalCollapse.Cond
