module

public import CriticalCollapse.Proofs.B0ChainB.SelectedAgreement
public import CriticalCollapse.Proofs.B0ChainB.Uniform
public import CriticalCollapse.Proofs.B0ChainB.DirectRegularity
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.In41Source
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.PhysicalExterior
public import CriticalCollapse.Proofs.B0ChainA.Ninth.ConvergenceSource

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 B0.Hyp51 Elem P51x289 B0ChainA DoubleNull
open scoped ContDiff

/-- Graph nodes B0-EXTPOS, B0-RPOS, B0-GAUGE and its three steps, B0-DATA,
B0-DEV, B0-BLOWUP, B0-MAX, B0-ALLMAX and B0-CLASS-a#a1/a2
: construct the complete chain on ONE selected
source background. The full IN41 and classical convergence producers are
instantiated internally, before constructing IN51 and SOL on those same
fields. All cutoffs depend only on n and Lambda and precede every cone,
width and field. The conclusions are direct source clauses, including
paper smoothness for the actual global fields, rather than another source. -/
theorem b0Chain_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
        ∀ Vflat ∈ Ioc 0 V₀,
        (∀ p ∈ regionExt uIn V₀,
              kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
              0 < kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
        ((∀ p ∈ b0P n uIn V₀ \ B0x287.gammaP n uIn, 0 < r p) ∧
            ∀ p ∈ regionExt uIn V₀,
              r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) ∧
        (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Vin := b0VGamma n uIn
            ContDiffOn ℝ 4 F (Icc Vin V₀) ∧
            (∀ V ∈ Icc Vin V₀,
              derivWithin F (Icc Vin V₀) V = 2 * partialV (b0P n uIn V₀) r (uIn, V) ∧
                0 < derivWithin F (Icc Vin V₀) V) ∧
            F Vin = 0 ∧
            (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
            (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
            derivWithin f (Ico uIn 0) uIn = 1 ∧
            Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
            Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
        (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Ψ := gaugePsi n uIn r
            let vStar := F 0
            let rIn := F Vflat / 2
            let D := gaugeD rIn vStar
            Ψ '' b0P n uIn Vflat = D ∧
            Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
            Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
            Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar,vStar)) ∧
            Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
            (fun V => (vStar,F V)) '' Icc 0 Vflat =
              {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
        (let rIn := gaugeF uIn r Vflat / 2
              let D := gaugeD rIn (gaugeF uIn r 0)
              ContDiffOn ℝ 3 (gaugeLapse n uIn V₀ Ω r) D ∧
              ContDiffOn ℝ 4 (gaugeRadius n uIn V₀ r) D ∧
              ContDiffOn ℝ 3 (gaugeScalar n uIn V₀ r φ) D ∧
              (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V₀ r (0, v) = v / 2) ∧
              ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V₀ r p ∧
                (gaugeRadius n uIn V₀ r p = 0 ↔ p ∈ centerLine)) ∧
        (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Ψ := gaugePsi n uIn r
            let Vin := b0VGamma n uIn
            let vStar := F 0
            let rIn := F Vflat / 2
            let D := gaugeD rIn vStar
            (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V₀)) (Icc Vin V₀) (F '' Icc Vin V₀) ∧ F Vin = 0) ∧
            ((∀ k : ℕ, 1 ≤ k →
              IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
              (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
              derivWithin f (Ico uIn 0) uIn = 1 ∧
              Tendsto f (𝓝[<] 0) (𝓝 vStar) ∧
              Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
            (0 < vStar ∧ vStar < 2 * rIn ∧
              Ψ '' b0P n uIn Vflat = D ∧
              Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
              Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
              Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
              Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
              (fun V => (vStar, F V)) '' Icc 0 Vflat =
                {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
            (ContDiffOn ℝ 3 (gaugeLapse n uIn V₀ Ω r) D ∧
              ContDiffOn ℝ 4 (gaugeRadius n uIn V₀ r) D ∧
              ContDiffOn ℝ 3 (gaugeScalar n uIn V₀ r φ) D ∧
              (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V₀ r (0, v) = v / 2) ∧
              ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V₀ r p ∧
                (gaugeRadius n uIn V₀ r p = 0 ↔ p ∈ centerLine))) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let rBg := gaugeF uIn r V₀ / 2
            (∀ ρ ∈ Icc 0 rIn,
              initialScalar n uIn V₀ r φ ρ =
                φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V₀) (2 * ρ))) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V₀ r φ) (Icc 0 rIn) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V₀ r φ) (Icc 0 rBg) ∧
            (Vflat < V₀ → rIn < rBg) ∧
            derivWithin (initialScalar n uIn V₀ r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            IsDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D
              (gaugeLapse n uIn V₀ Ω r) (gaugeRadius n uIn V₀ r) (gaugeScalar n uIn V₀ r φ)) ∧
        (let f := gaugef n uIn r
            let fi := Function.invFunOn f (Ico uIn 0)
            let vStar := gaugeF uIn r 0
            (∀ s ∈ Ico 0 vStar,
              gaugeScalar n uIn V₀ r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
            Tendsto (fun s => gaugeScalar n uIn V₀ r φ (s,s)) (𝓝[<] vStar) atTop) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D' Ω' r' φ' → D ⊆ D' →
              EqOn (gaugeLapse n uIn V₀ Ω r) Ω' D →
              EqOn (gaugeRadius n uIn V₀ r) r' D →
              EqOn (gaugeScalar n uIn V₀ r φ) φ' D → D' = D) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D' Ω' r' φ' →
              D' = D ∧ EqOn Ω' (gaugeLapse n uIn V₀ Ω r) D ∧
              EqOn r' (gaugeRadius n uIn V₀ r) D ∧ EqOn φ' (gaugeScalar n uIn V₀ r φ) D) ∧
        (ContDiffOn ℝ ∞ (paperLapse n Ω) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn)) ∧
        (let I := Ico uIn 0
            let f := gaugef n uIn r
            let fi := Function.invFunOn f I
            let vStar := gaugeF uIn r 0
            let rm := fun p : ℝ × ℝ => r (toUV n (fi p.1,fi p.2))
            let φm := fun p : ℝ × ℝ => φ (toUV n (fi p.1,fi p.2))
            let Ωm := fun p : ℝ × ℝ => paperLapse n Ω (fi p.1,fi p.2) /
              (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
            (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar)) ∧
            (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar ∧
            EqOn (gaugeLapse n uIn V₀ Ω r) Ωm (modelPast vStar) ∧
            EqOn (gaugeRadius n uIn V₀ r) rm (modelPast vStar) ∧
            EqOn (gaugeScalar n uIn V₀ r φ) φm (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeLapse n uIn V₀ Ω r) (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeRadius n uIn V₀ r) (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeScalar n uIn V₀ r φ) (modelPast vStar) ∧
            (∀ ρ ∈ Ico 0 (vStar / 2),
              initialScalar n uIn V₀ r φ ρ = gaugeScalar n uIn V₀ r φ (0,2 * ρ)) ∧
            ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
              ContDiffOn ℝ ∞ (initialScalar n uIn V₀ r φ) (Icc 0 ρ1)) ∧
        (let rIn := gaugeF uIn r Vflat / 2
         let D := gaugeD rIn (gaugeF uIn r 0)
         IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D
           (gaugeLapse n uIn V₀ Ω r) (gaugeRadius n uIn V₀ r)
           (gaugeScalar n uIn V₀ r φ)) := by
  obtain ⟨UI,hUI,C_I,hCI,hInterior⟩ := B0ChainARecovery.b0In41_source n hn Λ hΛ
  obtain ⟨UE,Vstar,CH,CE,hUE,hVstar,hCH,hCE,hExterior⟩ :=
    B0ChainARecovery.b0In51_of_full_in41_convergence n hn Λ C_I hΛ hCI
  have hCEpos : 0 < CE := lt_of_lt_of_le zero_lt_one hCE
  obtain ⟨US,hUS,hSol⟩ := b0Sol_withExterior_of_full_in41_in51 n hn Λ C_I CE hΛ hCI
  let w := b0c n^2+1
  let UP := (1/(2*b0K n Λ))^(1/w)
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hb _
  have hpow : UP^w = 1/(2*b0K n Λ) := by
    dsimp only [UP]
    simpa only [one_div] using Real.rpow_inv_rpow hb.le hw.ne'
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]
    unfold kappaLN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  let Uκ := min (1 / 2) ((κ / (4 * (CE * (κ / 2)))) ^ (1 / (2 - b0alpha n)))
  have hUκ : 0 < Uκ := b0Extpos_threshold_pos n κ CE hκ hCEpos
  obtain ⟨UC,hUC,VC,hVC,hConvergence⟩ := B0ChainANinth.b0_convergence_source n hn Λ CH hΛ hCH
  let Ubase := min UP (min UE US)
  have hUbase : 0 < Ubase := lt_min hUP (lt_min hUE hUS)
  refine ⟨min UI (min UC (min Uκ Ubase)),min Vstar VC,
    lt_min hUI (lt_min hUC (lt_min hUκ hUbase)),lt_min hVstar hVC,?_⟩
  intro uIn V₀ huAll huIn hV₀ hV
  have huI : |uIn| ≤ UI := huAll.trans (min_le_left _ _)
  have huC : |uIn| ≤ UC := huAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have husmall : |uIn| ≤ Uκ := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu : |uIn| ≤ Ubase := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huInterior : uIn ∈ Ico (-UI) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at huI
    linarith
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,hB0In31,hB0In41⟩ := hInterior uIn huInterior
  have hConv := hConvergence uIn V₀ huC huIn hV₀ (hV.trans (min_le_right _ _))
  have hVE : V₀ ≤ Vstar := hV.trans (min_le_left _ _)
  have hP1 : b0K n Λ * |uIn|^(b0c n^2+1) < 1 := by
    have hp := Real.rpow_le_rpow (abs_nonneg uIn) (hu.trans (min_le_left _ _)) hw.le
    rw [hpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have he : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
    rw [he] at hm
    exact hm.trans_lt (by norm_num)
  have huE : |uIn| ≤ UE := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huS : |uIn| ≤ US := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ωb,rb,φb,he,hs,hConsumer⟩ := hSol uIn huIn huS hP1 V₀ hV₀
    ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41
  obtain ⟨B,hD,eΩ,er,eφ,ΩE,rE,φE,hsE,hzero,hrows⟩ :=
    hExterior uIn V₀ huE huIn hV₀ hVE
      ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41 hConv
  have hsB : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) B.lapse B.radius B.scalar := by
    rw [← hD]
    exact B.solution
  have eo := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.1.continuousOn hs.2.2.1.continuousOn
    (fun p hp => (eΩ hp).trans (he.1 hp).symm)
  have er' := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.1.continuousOn hs.2.2.2.1.continuousOn
    (fun p hp => (er hp).trans (he.2.1 hp).symm)
  have ep := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.2.1.continuousOn hs.2.2.2.2.1.continuousOn
    (fun p hp => (eφ hp).trans (he.2.2 hp).symm)
  have hZero : ∀ u ∈ Ico uIn 0,
      ΩE (u,0) = Ωb (u,0) ∧ rE (u,0) = rb (u,0) ∧ φE (u,0) = φb (u,0) := by
    intro u hu
    have hp : (u,0) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn :=
      Or.inr ⟨hu.1,hu.2,rfl⟩
    exact ⟨(hzero u hu).1.trans (eo hp),
      (hzero u hu).2.1.trans (er' hp),(hzero u hu).2.2.trans (ep hp)⟩
  have hDE : regionExt uIn V₀ = Ico uIn 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
    tauto
  have hsExt : IsDoubleNullSolution 3 Λ (regionExt uIn V₀) ΩE rE φE := by
    rw [hDE]
    exact hsE
  have hExtposE := b0Extpos_fromSource_of_inputs
    (n := n) (Λ := Λ) (V0 := V₀) (Ω2 := ΩE) (r := rE) (φ := φE)
    (Ωminus := Ωb) (rminus := rb) (φminus := φb) κ CE hκ hCEpos husmall
    ⟨hsExt,(by
      rintro ⟨u,V⟩ ⟨hu,hu0,rfl⟩
      exact (hZero u ⟨hu,hu0⟩).1), (by
      rintro ⟨u,V⟩ ⟨hu,hu0,rfl⟩
      exact (hZero u ⟨hu,hu0⟩).2.1), (by
      rintro ⟨u,V⟩ ⟨hu,hu0,rfl⟩
      exact (hZero u ⟨hu,hu0⟩).2.2),
      (by simpa only [hDE,neg_div,sub_neg_eq_add,Nat.reduceAdd,κ] using hrows)⟩ hn
  obtain ⟨Ω,r,φ,hAgreement,hSOL⟩ := hConsumer ΩE rE φE ⟨hsE,hZero,hrows⟩
  have hExtpos : ∀ p ∈ regionExt uIn V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    intro p hp
    rw [DoubleNull.partialV_congr (show EqOn r rE (regionExt uIn V₀) from hDE ▸ hAgreement.2.1) hp]
    exact hExtposE p hp
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hSOL hExtpos hV₀
  have hGauge := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  have hDev := b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  have hMax := b0Max_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  refine ⟨hExtpos,?_,hFF,?_,?_,hGauge,?_,hDev,?_,hMax,?_,?_,?_,?_⟩
  · exact b0Rpos_fromSolution_of_inputs hn hΛ huIn hSOL hExtpos hV₀
  · exact b0GaugePsiImage_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  · exact b0GaugeModelFields_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  · exact b0Data_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  · exact b0Blowup_fromSolution_of_inputs hn hΛ huIn hSOL hExtpos hV₀
  · exact b0Allmax_fromSolution_of_inputs hn hΛ huIn hVflat hSOL hExtpos
  · exact b0ClassA1_fromSolution_of_inputs hSOL
  · exact b0ClassA2_actualFields_fromGauge_of_inputs hn huIn hV₀
      (b0ClassA1_fromSolution_of_inputs hSOL) hFF
  · exact ⟨hDev,hMax⟩


end CriticalCollapse.B0ChainB
